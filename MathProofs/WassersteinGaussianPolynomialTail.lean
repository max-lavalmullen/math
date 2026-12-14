import MathProofs.WassersteinGaussianClassicalHeat

/-! Uniform Gaussian domination of the polynomial factors in entropy,
target fluxes, and the classical heat derivatives. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem gaussian_polynomial_absorbed {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (n : ℕ) :
    (1+u)^n * Real.exp (-c*u) ≤
      (max 1 ((2*(n:ℝ)+2)/c))^n * Real.exp (-(c/2)*u) := by
  let T := c/(2*(n:ℝ)+2)
  let A := max 1 T⁻¹
  have hp : 0 < T := by dsimp [T]; positivity
  have hA : 0 ≤ A := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hAU : 1+u ≤ A*(1+T*u) := by
    have hAT : 1 ≤ A*T := by
      rw [← inv_mul_cancel₀ hp.ne']
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
    nlinarith [le_max_left 1 T⁻¹, mul_le_mul_of_nonneg_right hAT hu]
  have hEx : 1+T*u ≤ Real.exp (T*u) := by simpa only [add_comm] using Real.add_one_le_exp (T*u)
  have j := pow_le_pow_left₀ (by positivity : 0 ≤ 1+u)
    (hAU.trans (mul_le_mul_of_nonneg_left hEx hA)) n
  have hJ : (1+u)^n ≤ A^n*Real.exp ((n:ℝ)*T*u) := by
    have ee : (A*Real.exp (T*u))^n = A^n*Real.exp ((n:ℝ)*T*u) := by
      rw [mul_pow,← Real.exp_nat_mul]
      ring_nf
    rwa [ee] at j
  have he : (n:ℝ)*T ≤ c/2 := by
    dsimp [T]
    have p : 0 < 2*(n:ℝ)+2 := by positivity
    have hf : (n:ℝ)*(c/(2*(n:ℝ)+2)) = ((n:ℝ)*c)/(2*(n:ℝ)+2) := by ring
    rw [hf,div_le_iff₀ p]
    nlinarith
  have eqA : A = max 1 ((2*(n:ℝ)+2)/c) := by simp [A,T,inv_div]
  calc
    _ ≤ (A^n*Real.exp ((n:ℝ)*T*u))*Real.exp (-c*u) :=
      mul_le_mul_of_nonneg_right hJ (Real.exp_pos _).le
    _ = A^n*Real.exp (((n:ℝ)*T-c)*u) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    _ ≤ _ := by
      rw [← eqA]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg hA _)
      exact mul_le_mul_of_nonneg_right (by linarith) hu

theorem gaussian_polynomial_integrable {q : ℕ} {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (fun z : HeatCoord q ↦ (1+heatNormSq z)^n * Real.exp (-c*heatNormSq z)) volume := by
  have H : Integrable (fun z : HeatCoord q ↦
      (max 1 ((2*(n:ℝ)+2)/c))^n * Real.exp (-(c/2)*heatNormSq z)) volume :=
    (integrable_exp_heatNormSq (half_pos hc)).const_mul _
  have S : Measurable (heatNormSq (q:=q)) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2
  apply H.mono' (((measurable_const.add S).pow_const _).mul ((S.const_mul (-c)).exp)).aestronglyMeasurable
  exact Eventually.of_forall fun z ↦ by
    have h : 0 ≤ heatNormSq z := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change |(1+heatNormSq z)^n * Real.exp (-c*heatNormSq z)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact gaussian_polynomial_absorbed hc h n

theorem weighted_squared_displacement_bound {q : ℕ} {t : ℝ} (ht : 0 < t)
    (y z : HeatCoord q) :
    (∑ j,(z j-y j)^2)/(4*t) * gaussianRealHeatKernel t y z ≤
      heatNormalizingConstant q t := by
  let S := (∑ j,(z j-y j)^2)/(4*t)
  have hS : 0 ≤ S := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have K : 0 ≤ heatNormalizingConstant q t := by unfold heatNormalizingConstant; positivity
  have h : S*Real.exp (-S) ≤ 1 := by
    calc
      _ ≤ Real.exp S*Real.exp (-S) := mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (Real.add_one_le_exp _))
        (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  unfold gaussianRealHeatKernel
  rw [neg_div]
  change S*(heatNormalizingConstant q t * Real.exp (-S)) ≤ _
  rw [mul_left_comm]
  exact mul_le_of_le_one_right K h

#print axioms gaussian_polynomial_integrable
#print axioms weighted_squared_displacement_bound
end
end WassersteinHarmonicMapUniqueness
