import MathProofs.WassersteinGaussianWeakEntropyDensity
import MathProofs.WassersteinGaussianPolynomialTail

/-! Gaussian tails uniformly dominate the differentiated source density on
a positive-time slab, including the L¹ size of the original velocity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_source_coefficient_polynomial {q : ℕ} {a t R T c : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (hR : 0 ≤ R) (hT : 0 ≤ T) (hc : |c| ≤ T)
    (y z u : HeatCoord q) (hy : heatNormSq y ≤ R) :
    |c*gaussianKernelTimeFactor t y z + gaussianKernelLatentFactor t y z u| ≤
    (T*((q:ℝ)/(2*a)+(1+R)/(2*a^2)) +
      ((2+R)/(2*a))*∑ j, |u j|) * (1+heatNormSq z) := by
  let S := heatNormSq z
  let Y := heatNormSq y
  let P := ∑ j,(z j-y j)^2
  have hZ : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ht : 0 < t := ha.trans_le hat
  have den : 0 < 2*a := by positivity
  have Ht : |gaussianKernelTimeFactor t y z| ≤
      ((q:ℝ)/(2*a)+(1+R)/(2*a^2))*(1+S) := by
    unfold gaussianKernelTimeFactor
    change |-(q:ℝ)/(2*t)+P/(4*t^2)| ≤ _
    have H1 : (q:ℝ)/(2*t) ≤ (q:ℝ)/(2*a) :=
      div_le_div_of_nonneg_left (by positivity) den (by linarith)
    have H2 : P/(4*t^2) ≤ (S+R)/(2*a^2) := by
      calc
        _ ≤ P/(4*a^2) := div_le_div_of_nonneg_left hP (by positivity)
          (by nlinarith [sq_nonneg (t-a), mul_le_mul_of_nonneg_left hat ha.le])
        _ ≤ 2*(S+R)/(4*a^2) :=
          div_le_div_of_nonneg_right ((gaussian_sq_displacement_upper y z).trans (by
            change 2*(S+Y) ≤ 2*(S+R)
            linarith)) (by positivity)
        _ = _ := by ring
    have hh := (abs_add_le (-(q:ℝ)/(2*t)) (P/(4*t^2))).trans
      (by
        rw [neg_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)/(2*t)),
          abs_of_nonneg (by positivity : 0 ≤ P/(4*t^2))]
        )
    refine hh.trans ?_
    have H3 : S+R ≤ (1+R)*(1+S) := by nlinarith [mul_nonneg hR hZ]
    have H4 := div_le_div_of_nonneg_right H3 (show 0 ≤ 2*a^2 by positivity)
    have H6 : (q:ℝ)/(2*a) ≤ (q:ℝ)/(2*a)*(1+S) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have E : (1+R)*(1+S)/(2*a^2) = ((1+R)/(2*a^2))*(1+S) := by ring
    rw [E] at H4
    calc
      _ ≤ (q:ℝ)/(2*a)+(S+R)/(2*a^2) := add_le_add H1 H2
      _ ≤ (q:ℝ)/(2*a)*(1+S)+((1+R)/(2*a^2))*(1+S) := add_le_add H6 H4
      _ = _ := by ring
  have Hu : |gaussianKernelLatentFactor t y z u| ≤
      (((2+R)/(2*a))*∑ j, |u j|)*(1+S) := by
    have each (j : Fin q) : |z j-y j| ≤ (2+R)*(1+S) := by
      have iz : (z j)^2 ≤ S :=
        Finset.single_le_sum (fun k _ ↦ sq_nonneg (z k)) (Finset.mem_univ j)
      have iy : (y j)^2 ≤ R :=
        (Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k)) (Finset.mem_univ j)).trans hy
      have Hz := abs_le.mpr (show -(1+(z j)^2) ≤ z j ∧ z j ≤ 1+(z j)^2 by
        constructor <;> nlinarith [sq_nonneg (z j-1), sq_nonneg (z j+1)])
      have Hy := abs_le.mpr (show -(1+(y j)^2) ≤ y j ∧ y j ≤ 1+(y j)^2 by
        constructor <;> nlinarith [sq_nonneg (y j-1), sq_nonneg (y j+1)])
      have j := abs_sub_le (z j) 0 (y j)
      simp only [sub_zero,zero_sub,abs_neg] at j
      exact j.trans (by nlinarith [mul_nonneg hR hZ])
    unfold gaussianKernelLatentFactor
    rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*t)]
    have hh : |∑ j,(z j-y j)*u j| ≤ ((2+R)*(1+S))*∑ j,|u j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (each j) (abs_nonneg _)
    calc
      _ ≤ (((2+R)*(1+S))*∑ j,|u j|)/(2*t) :=
        div_le_div_of_nonneg_right hh (by positivity)
      _ ≤ (((2+R)*(1+S))*∑ j,|u j|)/(2*a) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
          den (by linarith)
      _ = _ := by ring
  have A := (abs_add_le (c*gaussianKernelTimeFactor t y z) (gaussianKernelLatentFactor t y z u))
  rw [abs_mul] at A
  refine A.trans ?_
  have Q := mul_le_mul hc Ht (abs_nonneg _) hT
  linarith

#print axioms gaussian_source_coefficient_polynomial
end
end WassersteinHarmonicMapUniqueness
