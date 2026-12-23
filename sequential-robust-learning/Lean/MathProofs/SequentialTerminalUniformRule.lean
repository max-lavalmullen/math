import MathProofs.SequentialFiniteTimeTail

/-! A sign-only quarter-amplitude forecast gives a uniform one-date upper
bound. This avoids identifying the terminal minimax solution to force a
nonzero response under local alternatives. -/
open Set Finset
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem countLikelihood_le_larger_side {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    {t k : ℕ} (h : t-k ≤ k) :
    countLikelihood x t k false ≤ countLikelihood x t k true := by
  let p := (1+x)/2
  let q := (1-x)/2
  have hq : 0 ≤ q := by dsimp [q]; linarith only [hx.2]
  have hqp : q ≤ p := by dsimp [p,q]; linarith only [hx.1]
  let j := k-(t-k)
  have hK : k = (t-k)+j := by dsimp [j]; omega
  have hE (a : ℝ) : a^k = a^(t-k)*a^j := by rw [←pow_add,←hK]
  have hp : 0 ≤ p := hq.trans hqp
  have hF : 1-p=q := by dsimp [p,q]; ring
  have hG : 1-q=p := by dsimp [p,q]; ring
  calc
    countLikelihood x t k false = (t.choose k:ℝ)*q^k*p^(t-k) := by
      change (t.choose k:ℝ)*q^k*(1-q)^(t-k) = (t.choose k:ℝ)*q^k*p^(t-k)
      rw [hG]
    _ = ((t.choose k:ℝ)*q^(t-k)*p^(t-k))*q^j := by rw [hE q]; ring
    _ ≤ ((t.choose k:ℝ)*q^(t-k)*p^(t-k))*p^j := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqp _) (by positivity)
    _ = (t.choose k:ℝ)*p^k*q^(t-k) := by rw [hE p]; ring
    _ = countLikelihood x t k true := by
      change (t.choose k:ℝ)*p^k*q^(t-k) = (t.choose k:ℝ)*p^k*(1-p)^(t-k)
      rw [hF]

private theorem countLikelihood_le_smaller_side {x : ℝ} (hx : x ∈ Set.Icc 0 1)
    {t k : ℕ} (h : k ≤ t-k) :
    countLikelihood x t k true ≤ countLikelihood x t k false := by
  let p := (1+x)/2
  let q := (1-x)/2
  have hq : 0 ≤ q := by dsimp [q]; linarith only [hx.2]
  have hqp : q ≤ p := by dsimp [p,q]; linarith only [hx.1]
  let j := t-k-k
  have hK : t-k = k+j := by dsimp [j]; omega
  have hE (a : ℝ) : a^(t-k) = a^k*a^j := by rw [←pow_add,←hK]
  have hp : 0 ≤ p := hq.trans hqp
  have hF : 1-p=q := by dsimp [p,q]; ring
  have hG : 1-q=p := by dsimp [p,q]; ring
  calc
    countLikelihood x t k true = (t.choose k:ℝ)*p^k*q^(t-k) := by
      change (t.choose k:ℝ)*p^k*(1-p)^(t-k) = _
      rw [hF]
    _ = ((t.choose k:ℝ)*p^k*q^k)*q^j := by rw [hE q]; ring
    _ ≤ ((t.choose k:ℝ)*p^k*q^k)*p^j := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqp _) (by positivity)
    _ = (t.choose k:ℝ)*q^k*p^(t-k) := by rw [hE p]; ring
    _ = countLikelihood x t k false := by
      change (t.choose k:ℝ)*q^k*p^(t-k) = (t.choose k:ℝ)*q^k*(1-q)^(t-k)
      rw [hG]

def terminalSignQuarter (t k : ℕ) : ℝ :=
  if t-k ≤ k then 1/4 else -(1/4)

theorem terminalSignQuarter_admissible (t : ℕ) : CountTerminalForecastAdmissible (terminalSignQuarter t) := by
  intro k
  unfold terminalSignQuarter
  split <;> norm_num

theorem terminalSignQuarter_pointwise {x : ℝ} (hx : x ∈ Set.Icc 0 1) (t k : ℕ) :
    (countOracle x t k-terminalSignQuarter t k)^2 ≤ 1/16 := by
  have hO := abs_le.mp (countOracle_abs_le hx t k)
  have hT : 0 ≤ 2*(countLikelihood x t k true+countLikelihood x t k false) := by
    rw [show 2*(countLikelihood x t k true+countLikelihood x t k false) = 4*countProbability x t k
      by unfold countProbability; ring]
    exact mul_nonneg (by norm_num) (countProbability_nonneg hx t k)
  unfold terminalSignQuarter
  split
  next h =>
    have hV : 0 ≤ countOracle x t k :=
      div_nonneg (sub_nonneg.mpr (countLikelihood_le_larger_side hx h)) hT
    have hh : |countOracle x t k-(1:ℝ)/4| ≤ 1/4 := abs_le.mpr ⟨by linarith only [hV],by linarith only [hO.2]⟩
    simpa only [sq_abs,show ((1:ℝ)/4)^2 = 1/16 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hh 2
  next h =>
    have hV : countOracle x t k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (countLikelihood_le_smaller_side hx (by omega))) hT
    have hh : |countOracle x t k- -((1:ℝ)/4)| ≤ 1/4 :=
      abs_le.mpr ⟨by linarith only [hO.1],by linarith only [hV]⟩
    simpa only [sq_abs,show ((1:ℝ)/4)^2 = 1/16 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem terminalSignQuarter_risk_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) (t : ℕ) :
    terminalCountRisk t x (terminalSignQuarter t) ≤ 1/16 := by
  unfold terminalCountRisk
  calc
    _ ≤ ∑ k ∈ range (t+1), countProbability x t k*(1/16:ℝ) := by
      exact sum_le_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (terminalSignQuarter_pointwise hx t k)
        (countProbability_nonneg hx t k))
    _ = _ := by rw [←sum_mul, countProbability_sum_one,one_mul]

theorem terminalCountRisk_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 1) (t : ℕ) (d : ℕ → ℝ) :
    0 ≤ terminalCountRisk t x d := by
  exact sum_nonneg (fun k _ ↦ mul_nonneg (countProbability_nonneg hx t k) (sq_nonneg _))

theorem countTerminalValue_le_sixteenth (t : ℕ) : countTerminalValue t ≤ 1/16 := by
  apply le_trans (b := sSup ((fun x ↦ terminalCountRisk t x (terminalSignQuarter t)) '' Set.Icc 0 1))
  · refine csInf_le ⟨0,?_⟩ ⟨_,terminalSignQuarter_admissible t,rfl⟩
    rintro _ ⟨d,hd,rfl⟩
    apply Real.sSup_nonneg
    rintro _ ⟨x,hx,rfl⟩
    exact terminalCountRisk_nonneg hx t d
  · apply csSup_le
    · exact ⟨_,0,by norm_num,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact terminalSignQuarter_risk_le hx t

#print axioms terminalSignQuarter_risk_le
#print axioms countTerminalValue_le_sixteenth
end
end MathProofs.SequentialRobustLearning
