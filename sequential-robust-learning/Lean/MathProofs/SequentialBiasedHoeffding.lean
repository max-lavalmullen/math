import MathProofs.SequentialLocalLikelihoodLimits
import Mathlib.Probability.Moments.SubGaussian

/-! Actual conditional Hoeffding tails uniformly through the revealing endpoint. -/
open scoped BigOperators ENNReal
open Set Finset Filter MeasureTheory ProbabilityTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

private theorem biased_bit_mgf {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) (b : ℝ) :
    ((1+x)/2)*Real.exp (b*(1-x))+(1-(1+x)/2)*Real.exp (b*(-1-x)) ≤ Real.exp (b^2/2) := by
  let p := (1+x)/2
  have hp : 0 ≤ p := by dsimp [p]; linarith [hx.1]
  have hP : p ≤ 1 := by dsimp [p]; linarith [hx.2]
  let μ := twoPointPrior 1 p
  haveI : IsProbabilityMeasure μ := by
    constructor
    change (twoPointPrior 1 p) univ = 1
    simp only [twoPointPrior,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hP) hp,sub_add_cancel,ENNReal.ofReal_one]
  let Y (u : ℝ) := 2*u-1-x
  have hM : Measurable Y := by dsimp [Y]; fun_prop
  have hSupp : ∀ᵐ u : ℝ ∂μ, u ∈ ({0,1} : Set ℝ) := by
    change ∀ᵐ u : ℝ ∂twoPointPrior 1 p, u ∈ ({0,1} : Set ℝ)
    rw [twoPointPrior,ae_add_measure_iff]
    have hset : MeasurableSet ({0,1} : Set ℝ) := by
      change MeasurableSet (({0} : Set ℝ) ∪ {1})
      exact (measurableSet_singleton (0:ℝ)).union (measurableSet_singleton (1:ℝ))
    constructor
    · exact Measure.ae_smul_measure ((ae_dirac_iff (a := (0:ℝ)) hset).2 (by simp : (0:ℝ) ∈ ({0,1} : Set ℝ))) _
    · exact Measure.ae_smul_measure ((ae_dirac_iff (a := (1:ℝ)) hset).2 (by simp : (1:ℝ) ∈ ({0,1} : Set ℝ))) _
  have hI : ∀ᵐ u ∂μ, Y u ∈ Set.Icc (-1-x) (1-x) := by
    filter_upwards [hSupp] with u hu
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    all_goals dsimp [Y]; constructor <;> linarith
  have hmean : (∫ u, Y u ∂μ) = 0 := by
    rw [integral_twoPointPrior 1 p hp hP]
    dsimp [Y,p]
    ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hM.aemeasurable hI hmean).mgf_le b
  rw [mgf,integral_twoPointPrior 1 p hp hP] at h
  have h0 : (1:ℝ)-x-(-1-x) = 2 := by ring
  rw [h0] at h
  norm_num at h
  have hONE : (2:ℝ)-1 = 1 := by norm_num
  simpa [Y,p,hONE,add_comm,add_left_comm,add_assoc] using h

theorem countLikelihood_centered_mgf {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 1) {t : ℕ} (ht : 0 < t) (r : ℝ) :
    (∑ k ∈ range (t+1), countLikelihood x t k true *
      Real.exp (r*(normalizedCount t k-x*Real.sqrt (t:ℝ)))) ≤ Real.exp (r^2/2) := by
  let b := r / Real.sqrt (t:ℝ)
  let p := (1+x)/2
  let U := p*Real.exp (b*(1-x))
  let V := (1-p)*Real.exp (b*(-1-x))
  have hR : (0:ℝ) < t := by exact_mod_cast ht
  have hS := Real.sqrt_pos.2 hR
  have hSS := Real.sq_sqrt hR.le
  have hE (k : ℕ) (hk : k ≤ t) :
      r*(normalizedCount t k-x*Real.sqrt (t:ℝ)) = (k:ℝ)*(b*(1-x))+((t-k:ℕ):ℝ)*(b*(-1-x)) := by
    rw [Nat.cast_sub hk]
    unfold normalizedCount b
    field_simp [hS.ne']
    linear_combination (-r*x)*hSS
  have hSum : (∑ k ∈ range (t+1), countLikelihood x t k true *
      Real.exp (r*(normalizedCount t k-x*Real.sqrt (t:ℝ)))) = (U+V)^t := by
    rw [add_pow]
    apply sum_congr rfl
    intro k hk
    rw [hE k (Nat.lt_succ_iff.mp (mem_range.mp hk)),Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
    simp only [countLikelihood,↓reduceIte,U,V,p,mul_pow]
    ring
  have h₀ : 0 ≤ U+V := by
    have hp : 0 ≤ p := by dsimp [p]; linarith [hx.1]
    have hP : p ≤ 1 := by dsimp [p]; linarith [hx.2]
    exact add_nonneg (mul_nonneg hp (Real.exp_nonneg _)) (mul_nonneg (sub_nonneg.mpr hP) (Real.exp_nonneg _))
  have h := pow_le_pow_left₀ h₀ (biased_bit_mgf hx b) t
  rw [← Real.exp_nat_mul] at h
  have hEq : (t:ℝ)*(b^2/2) = r^2/2 := by
    dsimp [b]
    rw [div_pow,hSS]
    field_simp [hR.ne']
    ring
  rw [hEq] at h
  rw [hSum]
  exact h

theorem conditional_count_lower_tail {x : ℝ} (hx : x ∈ Set.Icc 0 1) {t : ℕ} (ht : 0 < t)
    {R : ℝ} (hR : 0 ≤ R) :
    ∑ k ∈ (range (t+1)).filter (fun k ↦ normalizedCount t k ≤ x*Real.sqrt (t:ℝ)-R),
        countLikelihood x t k true ≤ Real.exp (-(R^2)/2) := by
  let Z (k : ℕ) := normalizedCount t k-x*Real.sqrt (t:ℝ)
  let S := (range (t+1)).filter (fun k ↦ normalizedCount t k ≤ x*Real.sqrt (t:ℝ)-R)
  calc
    _ ≤ ∑ k ∈ S, countLikelihood x t k true * Real.exp ((-R)*Z k-R^2) := by
      apply sum_le_sum
      intro k hk
      apply le_mul_of_one_le_right (countLikelihood_nonneg hx t k true)
      apply Real.one_le_exp_iff.mpr
      have hh : Z k ≤ -R := by linarith [(mem_filter.mp hk).2]
      nlinarith [mul_nonneg hR (sub_nonneg.mpr hh)]
    _ ≤ ∑ k ∈ range (t+1), countLikelihood x t k true * Real.exp ((-R)*Z k-R^2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ ↦
        mul_nonneg (countLikelihood_nonneg hx t k true) (Real.exp_nonneg _))
    _ = Real.exp (-(R^2)) * ∑ k ∈ range (t+1), countLikelihood x t k true * Real.exp ((-R)*Z k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ Real.exp (-(R^2)) * Real.exp (R^2/2) := mul_le_mul_of_nonneg_left
      (by simpa [Z] using countLikelihood_centered_mgf ⟨by linarith [hx.1],hx.2⟩ ht (-R))
      (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem local_conditional_count_halfMean_tail {T t : ℕ} {a : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hX : localAccuracy T a ≤ 1) :
    ∑ k ∈ (range (t+1)).filter (fun k ↦ normalizedCount t k ≤ a*Real.sqrt ((t:ℝ)/(T:ℝ))/2),
      countLikelihood (localAccuracy T a) t k true ≤ Real.exp (-(a^2*((t:ℝ)/(T:ℝ)))/8) := by
  have hg : localAccuracy T a * Real.sqrt (t:ℝ) = a*Real.sqrt ((t:ℝ)/(T:ℝ)) := by
    rw [localAccuracy,Real.sqrt_div (by positivity)]; ring
  have H := conditional_count_lower_tail (ht := ht)
    (show localAccuracy T a ∈ Set.Icc 0 1 from ⟨div_nonneg ha (Real.sqrt_nonneg _),hX⟩)
    (R := a*Real.sqrt ((t:ℝ)/(T:ℝ))/2) (by positivity)
  rw [hg,show a*Real.sqrt ((t:ℝ)/(T:ℝ))-a*Real.sqrt ((t:ℝ)/(T:ℝ))/2 =
    a*Real.sqrt ((t:ℝ)/(T:ℝ))/2 by ring] at H
  convert H using 2
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

#print axioms local_conditional_count_halfMean_tail
#print axioms countLikelihood_centered_mgf
#print axioms conditional_count_lower_tail
end
end MathProofs.SequentialRobustLearning
