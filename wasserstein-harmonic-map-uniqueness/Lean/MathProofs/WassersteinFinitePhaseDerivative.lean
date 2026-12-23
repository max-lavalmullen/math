import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A compact smooth scalar regularizer can be differentiated against a
phase law with merely integrable velocity. No density of that law is used. -/
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace Z]

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem compact_fun_uniform_norm_bound {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · have hz : f x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    rw [hz,norm_zero]
    exact le_max_right _ _

theorem finite_phase_smooth_scalar_kernel_hasFDerivAt (ρ : Measure Z)
    {y : Z → E} (my : Measurable y) {v : Z → H} (iv : Integrable v ρ)
    {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (x : E) :
    HasFDerivAt (fun u ↦ ∫ p, χ (u-y p) • v p ∂ρ)
      (∫ p, (fderiv ℝ χ (x-y p)).smulRight (v p) ∂ρ) x := by
  let f (u : E) (p : Z) := χ (u-y p) • v p
  let D (u : E) (p : Z) := (fderiv ℝ χ (u-y p)).smulRight (v p)
  have hC : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv le_rfl
  obtain ⟨C,hC'⟩ := compact_fun_uniform_norm_bound hχ.continuous hc
  obtain ⟨B,hB⟩ := compact_fun_uniform_norm_bound hC (hc.fderiv ℝ)
  have dfm (u : E) : AEStronglyMeasurable (f u) ρ :=
    ((hχ.continuous.measurable.comp (measurable_const.sub my)).aestronglyMeasurable).smul
      iv.aestronglyMeasurable
  have dDm (u : E) : AEStronglyMeasurable (D u) ρ := by
    have q : StronglyMeasurable (fun p ↦ fderiv ℝ χ (u-y p)) :=
      hC.comp_stronglyMeasurable (measurable_const.sub my).stronglyMeasurable
    exact (ContinuousLinearMap.smulRightL ℝ E H).continuous₂.comp_aestronglyMeasurable
      (q.aestronglyMeasurable.prodMk iv.aestronglyMeasurable)
  have ifx : Integrable (f x) ρ :=
    (iv.norm.const_mul C).mono' (dfm x) (ae_of_all _ fun p ↦ by
      exact (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_right (hC' _) (norm_nonneg _)))
  change HasFDerivAt (fun u ↦ ∫ p, f u p ∂ρ) (∫ p, D x p ∂ρ) x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun p ↦ B * ‖v p‖) (ε := 1) zero_lt_one
    (Eventually.of_forall dfm) ifx (dDm x)
  · refine ae_of_all _ fun p u _ ↦ ?_
    exact (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  · exact iv.norm.const_mul B
  · refine ae_of_all _ fun p u _ ↦ ?_
    have hu := (hχ.differentiable_one (x := u-y p)).hasFDerivAt
    have hd := (hasFDerivAt_id (𝕜:=ℝ) u).sub_const (y p)
    simpa only [f,D,ContinuousLinearMap.comp_id] using (hu.comp u hd).smul_const (v p)

theorem finite_phase_smooth_scalar_kernel_contDiff_one (ρ : Measure Z)
    {y : Z → E} (my : Measurable y) {v : Z → H} (iv : Integrable v ρ)
    {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    ContDiff ℝ 1 (fun u ↦ ∫ p, χ (u-y p) • v p ∂ρ) := by
  have hd (x) := finite_phase_smooth_scalar_kernel_hasFDerivAt ρ my iv hχ hc x
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun u ↦ ∫ p, χ (u-y p) • v p ∂ρ) =
    (fun x ↦ ∫ p, (fderiv ℝ χ (x-y p)).smulRight (v p) ∂ρ) from funext fun x ↦ (hd x).fderiv]
  let D (u : E) (p : Z) := (fderiv ℝ χ (u-y p)).smulRight (v p)
  have hC : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv le_rfl
  obtain ⟨B,hB⟩ := compact_fun_uniform_norm_bound hC (hc.fderiv ℝ)
  change Continuous (fun u ↦ ∫ p, D u p ∂ρ)
  refine continuous_of_dominated (bound := fun p ↦ B * ‖v p‖) (fun u ↦ ?_)
    (fun u ↦ ae_of_all _ fun p ↦ (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
        (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)))
    (iv.norm.const_mul B) (ae_of_all _ fun p ↦ ?_)
  · have q : StronglyMeasurable (fun p ↦ fderiv ℝ χ (u-y p)) :=
      hC.comp_stronglyMeasurable (measurable_const.sub my).stronglyMeasurable
    exact (ContinuousLinearMap.smulRightL ℝ E H).continuous₂.comp_aestronglyMeasurable
      (q.aestronglyMeasurable.prodMk iv.aestronglyMeasurable)
  · exact (ContinuousLinearMap.smulRightL ℝ E H).continuous₂.comp
      (((hC.comp (continuous_id.sub continuous_const)).prodMk continuous_const))

#print axioms finite_phase_smooth_scalar_kernel_contDiff_one
#print axioms compact_fun_uniform_norm_bound
#print axioms finite_phase_smooth_scalar_kernel_hasFDerivAt
end
end WassersteinHarmonicMapUniqueness
