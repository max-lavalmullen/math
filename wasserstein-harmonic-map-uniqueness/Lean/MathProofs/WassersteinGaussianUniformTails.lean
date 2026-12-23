import MathProofs.WassersteinGaussianDensity

/-! Uniform positive lower and Gaussian upper bounds when the unsmoothed
law has bounded Euclidean support and the heat time ranges over a
positive compact interval. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def heatNormalizingConstant (q : ℕ) (s : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * s))⁻¹ ^ q

def heatNormSq {q : ℕ} (z : Fin q → ℝ) := ∑ i, (z i)^2

theorem gaussianHeatDensity_eq_exp_sum {q : ℕ} (s : ℝ≥0) (y z : Fin q → ℝ) :
    gaussianHeatDensity s (y,z) =
      heatNormalizingConstant q s * Real.exp (-(∑ j,(z j-y j)^2)/(4*(s : ℝ))) := by
  unfold gaussianHeatDensity heatNormalizingConstant
  simp only [gaussianPDFReal_def, NNReal.coe_mul, NNReal.coe_ofNat,Prod.fst,Prod.snd]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  congr 1
  · congr 2 <;> ring
  · congr 1
    simp only [← Finset.sum_div, ← Finset.sum_neg_distrib]
    ring_nf

theorem heatNormalizingConstant_antitone {q : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    heatNormalizingConstant q b ≤ heatNormalizingConstant q a := by
  unfold heatNormalizingConstant
  have c : 0 < 4 * Real.pi * a := by have hp := Real.pi_pos; positivity
  have d : 4 * Real.pi * a ≤ 4 * Real.pi * b := by gcongr
  have h := (inv_le_inv₀ (Real.sqrt_pos.2 (c.trans_le d)) (Real.sqrt_pos.2 c)).2
    (Real.sqrt_le_sqrt d)
  exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) h _

theorem gaussian_sq_displacement_lower {q : ℕ} (u z : Fin q → ℝ) :
    heatNormSq z / 2 - heatNormSq u ≤ ∑ i, (z i-u i)^2 := by
  unfold heatNormSq
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ by nlinarith [sq_nonneg (z i - 2*u i)])

theorem gaussian_sq_displacement_upper {q : ℕ} (u z : Fin q → ℝ) :
    (∑ i, (z i-u i)^2) ≤ 2*(heatNormSq z+heatNormSq u) := by
  unfold heatNormSq
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ ↦ by nlinarith [sq_nonneg (z i+u i)])

theorem gaussian_heat_uniform_tail_pointwise {q : ℕ} {a b R : ℝ} {s : ℝ≥0}
    (ha : 0 < a) (hs₁ : a ≤ (s : ℝ)) (hs₂ : (s : ℝ) ≤ b)
    (u z : Fin q → ℝ) (hu : heatNormSq u ≤ R) :
    heatNormalizingConstant q b * Real.exp (-(2*(heatNormSq z+R))/(4*a)) ≤
      gaussianHeatDensity s (u,z) ∧
    gaussianHeatDensity s (u,z) ≤
      heatNormalizingConstant q a * Real.exp (-(heatNormSq z/2-R)/(4*b)) := by
  rw [gaussianHeatDensity_eq_exp_sum]
  let K := ∑ i, (z i-u i)^2
  have k₀ : 0 ≤ K := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hden₁ : 0 < 4*a := by positivity
  have hden₂ : 0 < 4*(s : ℝ) := by linarith
  have hden₃ : 0 < 4*b := by linarith
  have H₁ : -(2*(heatNormSq z+R))/(4*a) ≤ -K/(4*(s : ℝ)) := by
    simp only [neg_div,neg_le_neg_iff]
    calc
      K/(4*(s : ℝ)) ≤ K/(4*a) := div_le_div_of_nonneg_left k₀ hden₁ (by linarith)
      _ ≤ 2*(heatNormSq z+R)/(4*a) := div_le_div_of_nonneg_right
        ((gaussian_sq_displacement_upper u z).trans (by linarith)) hden₁.le
  have H₂ : -K/(4*(s : ℝ)) ≤ -(heatNormSq z/2-R)/(4*b) := by
    simp only [neg_div,neg_le_neg_iff]
    calc
      (heatNormSq z/2-R)/(4*b) ≤ K/(4*b) := div_le_div_of_nonneg_right
        ((by linarith : heatNormSq z/2-R ≤ heatNormSq z/2-heatNormSq u).trans
          (gaussian_sq_displacement_lower u z)) hden₃.le
      _ ≤ K/(4*(s : ℝ)) := div_le_div_of_nonneg_left k₀ hden₂ (by linarith)
  constructor
  · exact mul_le_mul (heatNormalizingConstant_antitone (ha.trans_le hs₁) hs₂)
      (Real.exp_le_exp.mpr H₁) (Real.exp_pos _).le (by unfold heatNormalizingConstant; positivity)
  · exact mul_le_mul (heatNormalizingConstant_antitone ha hs₁)
      (Real.exp_le_exp.mpr H₂) (Real.exp_pos _).le (by unfold heatNormalizingConstant; positivity)

theorem gaussian_heat_uniform_tail_mixture {q : ℕ} {a b R : ℝ} {s : ℝ≥0}
    (ha : 0 < a) (hs₁ : a ≤ (s : ℝ)) (hs₂ : (s : ℝ) ≤ b)
    (μ : Measure (Fin q → ℝ)) [IsProbabilityMeasure μ] (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (z : Fin q → ℝ) :
    heatNormalizingConstant q b * Real.exp (-(2*(heatNormSq z+R))/(4*a)) ≤
      (∫ y, gaussianHeatDensity s (y,z) ∂μ) ∧
    (∫ y, gaussianHeatDensity s (y,z) ∂μ) ≤
      heatNormalizingConstant q a * Real.exp (-(heatNormSq z/2-R)/(4*b)) := by
  let K := (Real.sqrt (2 * Real.pi * (2 * (s : ℝ))))⁻¹ ^ q
  have m : Measurable (fun y ↦ gaussianHeatDensity s (y,z)) :=
    (gaussianHeatDensity_measurable s q).comp (measurable_id.prodMk measurable_const)
  have I : Integrable (fun y ↦ gaussianHeatDensity s (y,z)) μ := by
    refine (integrable_const K).mono' m.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianHeatDensity_nonneg s (y,z))]
      exact gaussianHeatDensity_uniform s y z)
  constructor
  · have h := integral_mono_ae (integrable_const (μ := μ)
      (heatNormalizingConstant q b*Real.exp (-(2*(heatNormSq z+R))/(4*a)))) I
      (hu.mono (fun y h ↦ (gaussian_heat_uniform_tail_pointwise ha hs₁ hs₂ y z h).1))
    simpa using h
  · have h := integral_mono_ae I (integrable_const (μ := μ)
      (heatNormalizingConstant q a*Real.exp (-(heatNormSq z/2-R)/(4*b))))
      (hu.mono (fun y h ↦ (gaussian_heat_uniform_tail_pointwise ha hs₁ hs₂ y z h).2))
    simpa using h


theorem gaussian_heat_uniform_log_bounds {q : ℕ} {a b R : ℝ} {s : ℝ≥0}
    (ha : 0 < a) (hs₁ : a ≤ (s : ℝ)) (hs₂ : (s : ℝ) ≤ b)
    (μ : Measure (Fin q → ℝ)) [IsProbabilityMeasure μ] (hu : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (z : Fin q → ℝ) :
    let m := ∫ y, gaussianHeatDensity s (y,z) ∂μ
    0 < m ∧
    Real.log (heatNormalizingConstant q b) - (2*(heatNormSq z+R))/(4*a) ≤ Real.log m ∧
    Real.log m ≤ Real.log (heatNormalizingConstant q a) - (heatNormSq z/2-R)/(4*b) := by
  intro m
  have hb : 0 < b := ha.trans_le (hs₁.trans hs₂)
  have npos {t : ℝ} (ht : 0 < t) : 0 < heatNormalizingConstant q t := by
    unfold heatNormalizingConstant
    exact pow_pos (inv_pos.mpr (Real.sqrt_pos.2 (by have hp := Real.pi_pos; positivity))) _
  obtain ⟨L,U⟩ := gaussian_heat_uniform_tail_mixture ha hs₁ hs₂ μ hu z
  change heatNormalizingConstant q b * _ ≤ m at L
  change m ≤ heatNormalizingConstant q a * _ at U
  have Lpos : 0 < heatNormalizingConstant q b * Real.exp (-(2*(heatNormSq z+R))/(4*a)) :=
    mul_pos (npos hb) (Real.exp_pos _)
  have mp : 0 < m := Lpos.trans_le L
  have l := Real.log_le_log Lpos L
  have u := Real.log_le_log mp U
  rw [Real.log_mul (npos hb).ne' (Real.exp_pos _).ne',Real.log_exp,neg_div,← sub_eq_add_neg] at l
  rw [Real.log_mul (npos ha).ne' (Real.exp_pos _).ne',Real.log_exp,neg_div,← sub_eq_add_neg] at u
  exact ⟨mp,l,u⟩

#print axioms gaussian_heat_uniform_log_bounds

#print axioms gaussian_heat_uniform_tail_mixture
end
end WassersteinHarmonicMapUniqueness
