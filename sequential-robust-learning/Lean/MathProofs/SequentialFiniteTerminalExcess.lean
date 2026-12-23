import MathProofs.SequentialEarlyBayesFairEnergy
import MathProofs.SequentialTerminalFairEnergy

/-! A per-date excess-energy lower bound, with no limit of terminal
minimax rules or terminal optimal priors required. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1600000

def twoPointTerminalRisk (x w : ℝ) (t : ℕ) (d : ℕ → ℝ) : ℝ :=
  (1-w)*terminalCountRisk t 0 d+w*terminalCountRisk t x d

theorem countProbability_zero_eq_fair (t k : ℕ) : countProbability 0 t k = fairCount t k := by
  unfold countProbability fairCount countLikelihood
  simp only [Bool.false_eq_true,↓reduceIte]
  ring

theorem twoPoint_terminal_excess_eq {x w : ℝ} (hx : x ∈ Icc 0 1) (hw : w ∈ Ioo 0 1)
    (t : ℕ) (d : ℕ → ℝ) :
    twoPointTerminalRisk x w t d - twoPointTerminalRisk x w t (finiteBayes (twoPointPrior x w) t) =
      ∑ k ∈ Finset.range (t+1), ((1-w)*fairCount t k+w*countProbability x t k)*
        (d k-finiteBayes (twoPointPrior x w) t k)^2 := by
  let f := finiteBayes (twoPointPrior x w) t
  have hW : 0 < 1-w := sub_pos.mpr hw.2
  have hZ (k : ℕ) : countOracle 0 t k = 0 := by simp [countOracle,countLikelihood]
  have hExpand (g : ℕ → ℝ) : twoPointTerminalRisk x w t g =
      ∑ k ∈ Finset.range (t+1), ((1-w)*fairCount t k*(g k)^2+
        w*countProbability x t k*(countOracle x t k-g k)^2) := by
    unfold twoPointTerminalRisk terminalCountRisk
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hZ,countProbability_zero_eq_fair]
    ring
  rw [hExpand,hExpand,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  let A := (1-w)*fairCount t k
  let B := w*countProbability x t k
  let o := countOracle x t k
  have hK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp₀ : 0 < fairCount t k := by
    rw [fairCount_formula t k hK]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hK) (by positivity)
  have hA : 0 < A := mul_pos hW hp₀
  have hB : 0 ≤ B := mul_nonneg hw.1.le (countProbability_nonneg hx t k)
  have hAB : 0 < A+B := add_pos_of_pos_of_nonneg hA hB
  have hf : f k = B*o/(A+B) := by
    unfold f finiteBayes
    rw [integral_twoPointPrior _ _ hw.1.le hw.2.le,integral_twoPointPrior _ _ hw.1.le hw.2.le,
      hZ,mul_zero,mul_zero,zero_add,countProbability_zero_eq_fair]
    dsimp [A,B,o]
    ring
  have hg : (A*(d k)^2+B*(o-d k)^2)-(A*(f k)^2+B*(o-f k)^2) = (A+B)*(d k-f k)^2 := by
    rw [hf]
    field_simp [hAB.ne']
    ring
  exact hg

theorem twoPoint_terminal_excess_nonneg {x w : ℝ} (hx : x ∈ Icc 0 1) (hw : w ∈ Ioo 0 1)
    (t : ℕ) (d : ℕ → ℝ) :
    0 ≤ twoPointTerminalRisk x w t d -
      twoPointTerminalRisk x w t (finiteBayes (twoPointPrior x w) t) := by
  rw [twoPoint_terminal_excess_eq hx hw]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2.le) (fairCount_nonneg t k))
      (mul_nonneg hw.1.le (countProbability_nonneg hx t k))) (sq_nonneg _)

theorem twoPoint_terminal_excess_ge {x w : ℝ} (hx : x ∈ Icc 0 1) (hw : w ∈ Ioo 0 1)
    (t : ℕ) (d : ℕ → ℝ) :
    (1-w)* (∑ k ∈ Finset.range (t+1), fairCount t k*
      ((d k)^2/2-(finiteBayes (twoPointPrior x w) t k)^2)) ≤
      twoPointTerminalRisk x w t d - twoPointTerminalRisk x w t (finiteBayes (twoPointPrior x w) t) := by
  rw [twoPoint_terminal_excess_eq hx hw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  let f := finiteBayes (twoPointPrior x w) t
  let A := (1-w)*fairCount t k
  let B := w*countProbability x t k
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hw.2.le) (fairCount_nonneg t k)
  have hB : 0 ≤ B := mul_nonneg hw.1.le (countProbability_nonneg hx t k)
  have hI : (d k)^2/2-(f k)^2 ≤ (d k-f k)^2 := by
    nlinarith only [sq_nonneg (d k-2*f k)]
  have hII := mul_le_mul_of_nonneg_left hI hA
  have hIII := mul_le_mul_of_nonneg_right (show A ≤ A+B from le_add_of_nonneg_right hB) (sq_nonneg (d k-f k))
  change (1-w)*(fairCount t k*((d k)^2/2-(f k)^2)) ≤ (A+B)*(d k-f k)^2
  rw [←mul_assoc]
  exact hII.trans hIII

theorem twoPoint_terminal_excess_early {x w : ℝ} (hx : x ∈ Icc 0 1) (hw : w ∈ Ioo 0 1)
    {t : ℕ} (ht : 9 ≤ t) {d : ℕ → ℝ} (hd : IsCountTerminalMinimax t d)
    (hSmall : (w/(4*(1-w)))^2 * (2*(Real.exp ((t:ℝ)*x^2)-1+(t:ℝ)*x^2)) ≤
      Real.exp (-9)/1024) :
    (1-w)*(Real.exp (-9)/1024) ≤
      twoPointTerminalRisk x w t d - twoPointTerminalRisk x w t (finiteBayes (twoPointPrior x w) t) := by
  apply le_trans _ (twoPoint_terminal_excess_ge hx hw t d)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hw.2.le)
  simp only [mul_sub,←mul_div_assoc]
  rw [Finset.sum_sub_distrib,←Finset.sum_div]
  have hd₀ := terminal_minimax_fair_energy ht hd
  have hb₀ := (early_relative_Bayes_energy_le hx hw t).trans hSmall
  linarith only [hd₀,hb₀]

#print axioms twoPoint_terminal_excess_eq
#print axioms twoPoint_terminal_excess_ge
#print axioms twoPoint_terminal_excess_early
end
end MathProofs.SequentialRobustLearning
