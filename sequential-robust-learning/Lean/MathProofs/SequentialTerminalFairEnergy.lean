import MathProofs.SequentialTerminalLikelihoodSecondMoment
import MathProofs.SequentialSymmetricRiskTail

/-! A fixed local alternative forces every terminal minimax rule to put
positive squared energy under fair counts, uniformly in the date. -/
open scoped BigOperators
open Finset Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1600000

theorem count_state_loss_decomposition {x : ℝ} (hx : x ∈ Set.Icc 0 1) (t k : ℕ) (d : ℝ) :
    (countLikelihood x t k true*(1/2-d)^2+countLikelihood x t k false*(-1/2-d)^2)/2 =
      countProbability x t k * ((countOracle x t k-d)^2+1/4-(countOracle x t k)^2) := by
  let P := countLikelihood x t k true
  let M := countLikelihood x t k false
  have hp : 0 ≤ P := countLikelihood_nonneg hx _ _ _
  have hm : 0 ≤ M := countLikelihood_nonneg hx _ _ _
  change (P*(1/2-d)^2+M*(-1/2-d)^2)/2 =
    (P+M)/2*(((P-M)/(2*(P+M))-d)^2+1/4-((P-M)/(2*(P+M)))^2)
  by_cases hh : P+M = 0
  · have hP : P = 0 := by linarith
    have hM : M = 0 := by linarith
    simp [hP,hM]
  · field_simp [hh]
    ring

def normalizedHalfSign (t k : ℕ) : ℝ :=
  if normalizedCount t k > 0 then 1/2 else if normalizedCount t k < 0 then -(1/2) else 0

theorem normalizedCount_reflected {t k : ℕ} (hk : k ≤ t) :
    normalizedCount t (t-k) = -normalizedCount t k := by
  unfold normalizedCount
  rw [Nat.cast_sub hk,←neg_div]
  congr 1
  ring

theorem normalizedHalfSign_reflected {t k : ℕ} (hk : k ≤ t) :
    normalizedHalfSign t (t-k) = -normalizedHalfSign t k := by
  unfold normalizedHalfSign
  rw [normalizedCount_reflected hk]
  rcases lt_trichotomy (normalizedCount t k) 0 with h|h|h
  · rw [if_pos (neg_pos.mpr h),if_neg (not_lt.mpr h.le),if_pos h,neg_neg]
  · simp [h]
  · rw [if_neg (not_lt.mpr (neg_nonpos.mpr h.le)),if_pos (neg_lt_zero.mpr h),if_pos h]

theorem normalizedHalfSign_state_loss_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) {t : ℕ} (ht : 0 < t) :
    (∑ k ∈ range (t+1), (countLikelihood x t k true*(1/2-normalizedHalfSign t k)^2+
      countLikelihood x t k false*(-1/2-normalizedHalfSign t k)^2)/2) ≤
        Real.exp (-(x*Real.sqrt (t:ℝ))^2/2) := by
  let u (k : ℕ) := countLikelihood x t k true*(1/2-normalizedHalfSign t k)^2
  let v (k : ℕ) := countLikelihood x t k false*(-1/2-normalizedHalfSign t k)^2
  have huv : (∑ k ∈ range (t+1), v k) = ∑ k ∈ range (t+1), u k := by
    rw [←sum_range_reflect v]
    apply sum_congr rfl
    intro k hk
    have hK := Nat.lt_succ_iff.mp (mem_range.mp hk)
    dsimp [u,v]
    rw [countLikelihood_reflect hK,Bool.not_false,normalizedHalfSign_reflected hK]
    ring
  change (∑ k ∈ range (t+1), (u k+v k)/2) ≤ _
  rw [←sum_div,sum_add_distrib,huv,show ∀ x : ℝ, (x+x)/2=x by intro; ring]
  have hSum : (∑ k ∈ range (t+1), u k) =
      ∑ k ∈ (range (t+1)).filter (fun k ↦ normalizedCount t k ≤ 0), u k := by
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hk : normalizedCount t k ≤ 0
    · simp [hk]
    · simp [u,normalizedHalfSign,lt_of_not_ge hk,hk]
  rw [hSum]
  calc
    _ ≤ ∑ k ∈ (range (t+1)).filter (fun k ↦ normalizedCount t k ≤ 0),
        countLikelihood x t k true := by
      apply sum_le_sum
      intro k hk
      have hsingle : (1/2-normalizedHalfSign t k)^2 ≤ (1:ℝ) := by
        unfold normalizedHalfSign
        split_ifs <;> norm_num
      exact (mul_le_mul_of_nonneg_left hsingle (countLikelihood_nonneg hx t k true)).trans_eq (mul_one _)
    _ ≤ _ := by
      have H := conditional_count_lower_tail hx ht (R := x*Real.sqrt (t:ℝ))
        (mul_nonneg hx.1 (Real.sqrt_nonneg _))
      simpa only [sub_self] using H

theorem terminal_zero_risk_positive_trial {x : ℝ} (hx : x ∈ Set.Icc 0 1) {t : ℕ} (ht : 0 < t)
    (hTrial : 3 ≤ x*Real.sqrt (t:ℝ)) :
    (3:ℝ)/16 ≤ terminalCountRisk t x (fun _ ↦ 0) := by
  have hS := normalizedHalfSign_state_loss_le hx ht
  have hE : Real.exp (-(x*Real.sqrt (t:ℝ))^2/2) ≤ 1/16 := by
    have h4 : -(x*Real.sqrt (t:ℝ))^2/2 ≤ -4 := by nlinarith only [hTrial,sq_nonneg (x*Real.sqrt (t:ℝ)-3)]
    have hh : (16:ℝ) ≤ Real.exp 4 := by
      rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
      have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1:ℝ)]) 4
      norm_num at H ⊢
      exact H
    refine (Real.exp_le_exp.mpr h4).trans ?_
    rw [Real.exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (Real.exp_pos 4) (by norm_num : (0:ℝ) < 16)).2 hh
  have hP : (1:ℝ)/4 - terminalCountRisk t x (fun _ ↦ 0) ≤
      (∑ k ∈ range (t+1), (countLikelihood x t k true*(1/2-normalizedHalfSign t k)^2+
        countLikelihood x t k false*(-1/2-normalizedHalfSign t k)^2)/2) := by
    calc
      _ = ∑ k ∈ range (t+1), (countProbability x t k*(1/4)-countProbability x t k*(countOracle x t k)^2) := by
        unfold terminalCountRisk
        simp only [sub_zero]
        rw [sum_sub_distrib,←sum_mul,countProbability_sum_one,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro k _
        rw [count_state_loss_decomposition hx t k]
        have hN := mul_nonneg (countProbability_nonneg hx t k) (sq_nonneg (countOracle x t k-normalizedHalfSign t k))
        nlinarith only [hN]
  linarith only [hP,hS.trans hE]

theorem terminal_minimax_fair_energy {t : ℕ} (ht : 9 ≤ t) {d : ℕ → ℝ}
    (hd : IsCountTerminalMinimax t d) :
    Real.exp (-9)/256 ≤ ∑ k ∈ range (t+1), fairCount t k*(d k)^2 := by
  have ht₀ : 0 < t := by omega
  have ht₁ : 0 < Real.sqrt (t:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast ht₀)
  let x := (3:ℝ)/Real.sqrt (t:ℝ)
  have hx : x ∈ Set.Icc 0 1 := ⟨by dsimp [x]; positivity,(div_le_one ht₁).2 (by
    have H : (9:ℝ) ≤ t := by exact_mod_cast ht
    rw [← show Real.sqrt (9:ℝ) = 3 by norm_num]
    exact Real.sqrt_le_sqrt H)⟩
  have hTrial : 3 ≤ x*Real.sqrt (t:ℝ) := by dsimp [x]; rw [div_mul_cancel₀ _ ht₁.ne']
  have hHi := terminal_zero_risk_positive_trial hx ht₀ hTrial
  have hAd (k : ℕ) : |d k| ≤ (1:ℝ)/2 := abs_le.mpr ⟨by linarith only [(hd.1 k).1],(hd.1 k).2⟩
  have hBound : BddAbove ((fun x ↦ terminalCountRisk t x d) '' Set.Icc 0 1) := by
    refine ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    unfold terminalCountRisk
    calc
      _ ≤ ∑ k ∈ range (t+1), countProbability y t k := by
        apply sum_le_sum
        intro k _
        have h := (abs_sub _ _).trans (add_le_add (countOracle_abs_le hy t k) (hAd k))
        have hs : (countOracle y t k-d k)^2 ≤ 1 := by
          simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h.trans_eq (by norm_num : (1/2:ℝ)+1/2=1)) 2
        exact (mul_le_mul_of_nonneg_left hs (countProbability_nonneg hy t k)).trans_eq (mul_one _)
      _ = _ := countProbability_sum_one y t
  have hR : terminalCountRisk t x d ≤ (1:ℝ)/16 :=
    (le_csSup hBound ⟨x,hx,rfl⟩).trans (hd.2 ▸ countTerminalValue_le_sixteenth t)
  have hTriangle : terminalCountRisk t x (fun _ ↦ 0) ≤ 2*terminalCountRisk t x d +
      2*∑ k ∈ range (t+1), countProbability x t k*(d k)^2 := by
    unfold terminalCountRisk
    simp only [sub_zero]
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro k _
    have h : (countOracle x t k)^2 ≤ 2*(countOracle x t k-d k)^2+2*(d k)^2 := by
      nlinarith [sq_nonneg (countOracle x t k-2*d k)]
    have H := mul_le_mul_of_nonneg_left h (countProbability_nonneg hx t k)
    convert H using 1 <;> ring
  have hM : (1:ℝ)/32 ≤ ∑ k ∈ range (t+1), countProbability x t k*(d k)^2 := by
    linarith only [hHi,hTriangle,hR]
  have hCS := terminal_expectation_square_le_fair_energy (x := x) t (fun k ↦ (d k)^2)
  have hCube : (∑ k ∈ range (t+1), fairCount t k*((d k)^2)^2) ≤
      (1/4:ℝ)*∑ k ∈ range (t+1), fairCount t k*(d k)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    have hh : (d k)^2 ≤ (1:ℝ)/4 := by
      simpa only [sq_abs,show ((1:ℝ)/2)^2=1/4 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) (hAd k) 2
    have h := mul_le_mul_of_nonneg_left hh (mul_nonneg (fairCount_nonneg t k) (sq_nonneg (d k)))
    convert h using 1 <;> ring
  have hLoc : (t:ℝ)*x^2 = 9 := by
    dsimp [x]
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp [show (t:ℝ) ≠ 0 by positivity] <;> norm_num
  have hLo := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/32) hM 2).trans
    (hCS.trans (mul_le_mul_of_nonneg_left hCube (Real.exp_nonneg _)))
  rw [hLoc] at hLo
  have hExp : Real.exp (-9) = (Real.exp 9)⁻¹ := Real.exp_neg _
  have hp : 0 < Real.exp (9:ℝ) := Real.exp_pos _
  rw [hExp,show (Real.exp 9)⁻¹/256 = 1/(Real.exp 9*256) by field_simp,
    div_le_iff₀ (by positivity : 0 < Real.exp 9*256)]
  nlinarith only [hLo]

#print axioms terminal_zero_risk_positive_trial
#print axioms terminal_minimax_fair_energy
end
end MathProofs.SequentialRobustLearning
