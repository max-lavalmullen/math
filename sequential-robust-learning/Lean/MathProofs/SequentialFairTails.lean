import MathProofs.SequentialFairReference
import Mathlib.Probability.Moments.SubGaussian

/-! Exact standardized fair-bit moment generating function and
uniform exponential tails with all fixed polynomial weights. -/
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Finset
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem real_cosh_le_exp_sq_half (r : ℝ) : Real.cosh r ≤ Real.exp (r^2/2) := by
  let ν := twoPointPrior 2 (1/2)
  haveI : IsProbabilityMeasure ν := by
    constructor
    change twoPointPrior 2 (1/2) Set.univ = 1
    norm_num [twoPointPrior, Measure.add_apply, Measure.smul_apply]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have ha : ∀ᵐ x ∂ν, x-1 ∈ Icc (-1:ℝ) 1 := by
    rw [ae_iff]
    have hm : MeasurableSet {x : ℝ | ¬ (x-1 ∈ Icc (-1:ℝ) 1)} :=
      (measurableSet_Icc.preimage (measurable_id.sub_const 1)).compl
    change twoPointPrior 2 (1/2) _ = 0
    simp [twoPointPrior,Measure.add_apply,Measure.smul_apply, Measure.dirac_apply' _ hm]
    <;> norm_num
  have hc : (∫ x, x-1 ∂ν) = 0 := by
    change (∫ x, x-1 ∂twoPointPrior 2 (1/2)) = _
    rw [integral_twoPointPrior _ _ (by norm_num) (by norm_num)]
    norm_num
  have hg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((measurable_id.sub_const (1:ℝ)).aemeasurable) ha hc
  have H := hg.mgf_le r
  rw [mgf] at H
  change (∫ x, Real.exp (r*(x-1)) ∂twoPointPrior 2 (1/2)) ≤ _ at H
  rw [integral_twoPointPrior _ _ (by norm_num) (by norm_num)] at H
  have hN : (‖(1:ℝ)-(-1)‖₊ / 2)^2 = (1:ℝ≥0) := by
    apply NNReal.eq
    change (((‖(1:ℝ)-(-1)‖₊ / 2)^2 : ℝ≥0) : ℝ) = 1
    push_cast
    norm_num [Real.norm_eq_abs]
  rw [hN] at H
  rw [Real.cosh_eq]
  norm_num only [sub_zero,zero_sub,mul_neg,mul_one,one_mul,NNReal.coe_one] at H
  convert H using 1
  · ring_nf


def normalizedCount (t k : ℕ) : ℝ :=
  (2*(k:ℝ)-(t:ℝ)) / Real.sqrt (t:ℝ)

theorem fairCount_nonneg (t k : ℕ) : 0 ≤ fairCount t k := by
  unfold fairCount
  exact countLikelihood_nonneg (by norm_num : (0:ℝ) ∈ Set.Icc 0 1) t k true

theorem fairCount_exp_affine (t : ℕ) (b : ℝ) :
    (∑ k ∈ range (t+1), fairCount t k * Real.exp (b*(2*(k:ℝ)-(t:ℝ)))) = (Real.cosh b)^t := by
  have hC : Real.cosh b = Real.exp b / 2 + Real.exp (-b) / 2 := by rw [Real.cosh_eq]; ring
  rw [hC, add_pow]
  apply sum_congr rfl
  intro k hk
  have hkt := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [fairCount_formula t k hkt,
    show b*(2*(k:ℝ)-(t:ℝ)) = (k:ℝ)*b + ((t-k:ℕ):ℝ)*(-b) by rw [Nat.cast_sub hkt]; ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  have HE : (1/2:ℝ)^t = (2:ℝ)⁻¹ ^ k * (2:ℝ)⁻¹ ^ (t-k) := by
    rw [← pow_add,Nat.add_sub_of_le hkt,one_div]
  rw [HE]
  simp only [div_eq_mul_inv,mul_pow]
  ring

theorem fairCount_exp_normalized_le (t : ℕ) (r : ℝ) :
    (∑ k ∈ range (t+1), fairCount t k * Real.exp (r * normalizedCount t k)) ≤
      Real.exp (r^2/2) := by
  by_cases ht : t = 0
  · subst t
    norm_num [fairCount,countLikelihood,normalizedCount,Real.one_le_exp_iff] <;> positivity
  let b := r / Real.sqrt (t:ℝ)
  have he (k : ℕ) : r * normalizedCount t k = b*(2*(k:ℝ)-(t:ℝ)) := by
    unfold normalizedCount b
    ring
  simp_rw [he]
  rw [fairCount_exp_affine]
  have H := pow_le_pow_left₀ (Real.cosh_pos b).le (real_cosh_le_exp_sq_half b) t
  rw [← Real.exp_nat_mul] at H
  have hR : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hE : (t:ℝ)*(b^2/2) = r^2/2 := by
    have hS := Real.sqrt_pos.2 hR
    unfold b
    rw [div_pow,Real.sq_sqrt hR.le]
    field_simp [hR.ne'] <;> ring
  simpa [hE] using H

theorem fairCount_exp_abs_le (t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ k ∈ range (t+1), fairCount t k * Real.exp (r * |normalizedCount t k|)) ≤
      2 * Real.exp (r^2/2) := by
  calc
    _ ≤ ∑ k ∈ range (t+1), fairCount t k *
        (Real.exp (r * normalizedCount t k) + Real.exp ((-r) * normalizedCount t k)) := by
      apply sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (fairCount_nonneg t k)
      rcases le_or_gt 0 (normalizedCount t k) with h|h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [abs_of_neg h, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib]
      have h₁ := fairCount_exp_normalized_le t r
      have h₂ := fairCount_exp_normalized_le t (-r)
      simp only [neg_sq] at h₂
      linarith

theorem fairCount_subgaussian_tail (t : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∑ k ∈ (range (t+1)).filter (fun k ↦ R ≤ |normalizedCount t k|), fairCount t k) ≤
      2 * Real.exp (-(R^2)/2) := by
  calc
    _ ≤ ∑ k ∈ (range (t+1)).filter (fun k ↦ R ≤ |normalizedCount t k|),
        fairCount t k * Real.exp (R*|normalizedCount t k|-R^2) := by
      apply sum_le_sum
      intro k hk
      exact le_mul_of_one_le_right (fairCount_nonneg t k) (Real.one_le_exp_iff.mpr (by
        have h := mul_le_mul_of_nonneg_left (mem_filter.mp hk).2 hR
        linarith [show R^2 = R*R by ring]))
    _ ≤ ∑ k ∈ range (t+1), fairCount t k * Real.exp (R*|normalizedCount t k|-R^2) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ ↦ by
        have := fairCount_nonneg t k
        positivity)
    _ = Real.exp (-(R^2)) *
        ∑ k ∈ range (t+1), fairCount t k * Real.exp (R*|normalizedCount t k|) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ Real.exp (-(R^2)) * (2 * Real.exp (R^2/2)) :=
      mul_le_mul_of_nonneg_left (fairCount_exp_abs_le t hR) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc,mul_comm _ 2,mul_assoc,← Real.exp_add]; ring_nf

theorem fairCount_weighted_tail (t n : ℕ) {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) :
    (∑ k ∈ (range (t+1)).filter (fun k ↦ R ≤ |normalizedCount t k|),
        fairCount t k * |normalizedCount t k|^n * Real.exp (A*|normalizedCount t k|)) ≤
      2 * Real.exp ((A+n+1)^2/2-R) := by
  let K := (range (t+1)).filter (fun k ↦ R ≤ |normalizedCount t k|)
  let z (k : ℕ) := |normalizedCount t k|
  have hz (k : ℕ) : 0 ≤ z k := abs_nonneg _
  have H (k : ℕ) (hk : k ∈ K) :
      z k ^ n * Real.exp (A*z k) ≤ Real.exp (-R) * Real.exp ((A+n+1)*z k) := by
    have h1 : z k ^ n ≤ Real.exp ((n:ℝ)*z k) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (hz k) (by linarith [Real.add_one_le_exp (z k)]) n
    have h2 : (n:ℝ)*z k+A*z k ≤ -R + (A+n+1)*z k := by
      have h := (mem_filter.mp hk).2
      change R ≤ z k at h
      linarith
    calc
      _ ≤ Real.exp ((n:ℝ)*z k)*Real.exp (A*z k) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr h2
  calc
    _ ≤ ∑ k ∈ K, fairCount t k * (Real.exp (-R) * Real.exp ((A+n+1)*z k)) := by
      apply sum_le_sum
      intro k hk
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (H k hk) (fairCount_nonneg t k)
    _ ≤ ∑ k ∈ range (t+1), fairCount t k * (Real.exp (-R) * Real.exp ((A+n+1)*z k)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ ↦ by
        have := fairCount_nonneg t k
        positivity)
    _ = Real.exp (-R) * ∑ k ∈ range (t+1), fairCount t k * Real.exp ((A+n+1)*z k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ Real.exp (-R) * (2 * Real.exp ((A+n+1)^2/2)) :=
      mul_le_mul_of_nonneg_left (fairCount_exp_abs_le t (by positivity)) (Real.exp_nonneg _)
    _ = _ := by rw [← mul_assoc,mul_comm _ 2,mul_assoc,← Real.exp_add]; ring_nf

#print axioms real_cosh_le_exp_sq_half
#print axioms fairCount_exp_affine
#print axioms fairCount_exp_normalized_le
#print axioms fairCount_subgaussian_tail
#print axioms fairCount_weighted_tail
end
end MathProofs.SequentialRobustLearning
