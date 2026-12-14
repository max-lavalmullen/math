import MathProofs.SequentialTerminalLikelihoodSecondMoment
import MathProofs.SequentialFairGaussianTests

/-! The sequential two-point Bayes rule has vanishing fair-count energy
at sufficiently early relative dates. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1500000

theorem relativeCount_product {x : ℝ} {t k : ℕ} (hk : k ≤ t) :
    relativeCount x t k true * relativeCount x t k false = (1-x^2)^t := by
  simp only [relativeCount,↓reduceIte,Bool.false_eq_true,sub_neg_eq_add,←sub_eq_add_neg]
  calc
    _ = ((1+x)*(1-x))^k*((1-x)*(1+x))^(t-k) := by simp only [mul_pow]; ring
    _ = _ := by rw [show (1+x)*(1-x) = 1-x^2 by ring,show (1-x)*(1+x) = 1-x^2 by ring,
      ←pow_add,Nat.add_sub_of_le hk]

theorem fairCount_relative_difference_square (x : ℝ) (t : ℕ) :
    (∑ k ∈ Finset.range (t+1), fairCount t k*(relativeCount x t k true-relativeCount x t k false)^2) =
      2*((1+x^2)^t-(1-x^2)^t) := by
  have hCross : (∑ k ∈ Finset.range (t+1), fairCount t k*
      (relativeCount x t k true*relativeCount x t k false)) = (1-x^2)^t := by
    calc
      _ = ∑ k ∈ Finset.range (t+1), fairCount t k*(1-x^2)^t := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [relativeCount_product (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      _ = _ := by rw [←Finset.sum_mul,fairCount_sum_one,one_mul]
  calc
    _ = ∑ k ∈ Finset.range (t+1), (fairCount t k*(relativeCount x t k true)^2+
         fairCount t k*(relativeCount x t k false)^2-
           2*(fairCount t k*(relativeCount x t k true*relativeCount x t k false))) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
        fairCount_relative_square_sum,fairCount_relative_square_sum,hCross]
      ring

theorem count_probability_mul_oracle_eq {x : ℝ} (hx : x ∈ Icc 0 1) (t k : ℕ) :
    countProbability x t k * countOracle x t k =
      (countLikelihood x t k true-countLikelihood x t k false)/4 := by
  let P := countLikelihood x t k true
  let M := countLikelihood x t k false
  have hp : 0 ≤ P := countLikelihood_nonneg hx _ _ _
  have hm : 0 ≤ M := countLikelihood_nonneg hx _ _ _
  change (P+M)/2*((P-M)/(2*(P+M))) = (P-M)/4
  by_cases hh : P+M = 0
  · have hP : P = 0 := by linarith
    have hM : M = 0 := by linarith
    simp [hP,hM]
  · field_simp [hh] <;> ring

theorem finiteTwoPointBayes_relative {x w : ℝ} (hx : x ∈ Icc 0 1) (hw : w ∈ Ioo 0 1)
    {t k : ℕ} (hk : k ≤ t) :
    finiteBayes (twoPointPrior x w) t k =
      (w*(relativeCount x t k true-relativeCount x t k false)) /
        (4*(1-w+w*terminalMarginalRatio x t k)) := by
  have hFair : 0 < fairCount t k := by
    rw [fairCount_formula t k hk]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hk) (by positivity)
  have hEq : countProbability 0 t k = fairCount t k := by
    simp [countProbability,fairCount,countLikelihood]
  have hZ : countOracle 0 t k = 0 := by simp [countOracle,countLikelihood]
  unfold finiteBayes
  rw [integral_twoPointPrior _ _ hw.1.le hw.2.le,integral_twoPointPrior _ _ hw.1.le hw.2.le,
    hZ,mul_zero,mul_zero,zero_add,hEq,count_probability_mul_oracle_eq hx,
    countProbability_eq_relative x hk,countLikelihood_eq_fair_mul_relative _ _ _ true hk,
    countLikelihood_eq_fair_mul_relative _ _ _ false hk]
  have hRatio : 0 ≤ terminalMarginalRatio x t k := by
    unfold terminalMarginalRatio
    simp only [relativeCount,↓reduceIte,Bool.false_eq_true,←sub_eq_add_neg,sub_neg_eq_add]
    exact div_nonneg (add_nonneg (mul_nonneg (pow_nonneg (by linarith only [hx.1] : 0 ≤ 1+x) _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (pow_nonneg (by linarith only [hx.1] : 0 ≤ 1+x) _))) (by norm_num)
  have hD : 0 < 1-w+w*terminalMarginalRatio x t k :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hw.2) (mul_nonneg hw.1.le hRatio)
  have hDF : (1-w)*fairCount t k+w*(fairCount t k*terminalMarginalRatio x t k) =
      fairCount t k*(1-w+w*terminalMarginalRatio x t k) := by ring
  rw [hDF]
  field_simp [hFair.ne',hD.ne']
  ring

theorem early_relative_Bayes_energy_le {x w : ℝ} (hx : x ∈ Icc 0 1) (hw : w ∈ Ioo 0 1) (t : ℕ) :
    (∑ k ∈ Finset.range (t+1), fairCount t k*(finiteBayes (twoPointPrior x w) t k)^2) ≤
      (w/(4*(1-w)))^2 * (2*(Real.exp ((t:ℝ)*x^2)-1+(t:ℝ)*x^2)) := by
  have hRatio (k : ℕ) : 0 ≤ terminalMarginalRatio x t k := by
    unfold terminalMarginalRatio
    simp only [relativeCount,↓reduceIte,Bool.false_eq_true,←sub_eq_add_neg,sub_neg_eq_add]
    exact div_nonneg (add_nonneg (mul_nonneg (pow_nonneg (by linarith only [hx.1] : 0 ≤ 1+x) _) (pow_nonneg (sub_nonneg.mpr hx.2) _))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (pow_nonneg (by linarith only [hx.1] : 0 ≤ 1+x) _))) (by norm_num)
  have hW : 0 < 1-w := sub_pos.mpr hw.2
  let C := w/(4*(1-w))
  calc
    _ ≤ ∑ k ∈ Finset.range (t+1), C^2 * (fairCount t k*
         (relativeCount x t k true-relativeCount x t k false)^2) := by
      apply Finset.sum_le_sum
      intro k hk
      let D := relativeCount x t k true-relativeCount x t k false
      have hD : 4*(1-w) ≤ 4*(1-w+w*terminalMarginalRatio x t k) := by
        linarith only [mul_nonneg hw.1.le (hRatio k)]
      have hPos : 0 < 4*(1-w) := by positivity
      have hB : |finiteBayes (twoPointPrior x w) t k| ≤ C*|D| := by
        rw [finiteTwoPointBayes_relative hx hw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
          abs_div,abs_mul,abs_of_nonneg hw.1.le,abs_of_nonneg (hPos.le.trans hD)]
        exact (div_le_div_of_nonneg_left (mul_nonneg hw.1.le (abs_nonneg D)) hPos hD).trans_eq (by
          dsimp [C,D]; ring)
      have H := pow_le_pow_left₀ (abs_nonneg _) hB 2
      rw [sq_abs,mul_pow,sq_abs] at H
      have H' := mul_le_mul_of_nonneg_left H (fairCount_nonneg t k)
      exact H'.trans_eq (by ring)
    _ = C^2*(2*((1+x^2)^t-(1-x^2)^t)) := by
      rw [←Finset.mul_sum,fairCount_relative_difference_square]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hp : (1+x^2)^t ≤ Real.exp ((t:ℝ)*x^2) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (x^2)) _
      have hm : 1-(t:ℝ)*x^2 ≤ (1-x^2)^t := by
        have hx2 := pow_le_pow_left₀ hx.1 hx.2 2
        have H := one_add_mul_le_pow (a := -(x^2)) (by nlinarith only [hx2]) t
        simpa only [←sub_eq_add_neg,mul_neg] using H
      linarith only [hp,hm]

#print axioms fairCount_relative_difference_square
#print axioms early_relative_Bayes_energy_le
end
end MathProofs.SequentialRobustLearning
