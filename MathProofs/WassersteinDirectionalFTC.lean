import MathProofs.WassersteinFiniteMassAction
import MathProofs.WassersteinSmoothDirectional
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! The exact averaged derivative representation, Jensen estimate,
and translation-invariant bound behind the scalar EVI cross term. -/
open MeasureTheory Set Filter
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalarDQ_average {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (x z : E) {t : ℝ} (ht : t ≠ 0) :
    scalarDQ f t x z = ∫ u : ℝ in Icc (0 : ℝ) 1, fderiv ℝ f (x + (u*t) • z) z := by
  let F : ℝ → ℝ := fun u ↦ f (x + (u*t) • z)
  let G : ℝ → ℝ := fun u ↦ fderiv ℝ f (x + (u*t) • z) z
  have dl (u : ℝ) : HasDerivAt (fun u : ℝ ↦ x + (u*t) • z) (t • z) u := by
    simpa using (((hasDerivAt_id u).mul_const t).smul_const z).const_add x
  have d (u : ℝ) : HasDerivAt F (t * G u) u := by
    simpa [F, G] using ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u (dl u)
  have c : Continuous G := by
    have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    exact ((hf'.comp (by fun_prop : Continuous fun u : ℝ ↦ x + (u*t) • z)).clm_apply
      continuous_const)
  have main : (∫ u : ℝ in (0 : ℝ)..1, t * G u) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ d u)
      ((continuous_const.mul c).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at main
  simp [F] at main
  unfold scalarDQ
  rw [div_eq_iff ht, mul_comm]
  exact main.symm

theorem scalarDQ_sq_le_average_sq {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (x z : E) {t : ℝ} (ht : t ≠ 0) :
    scalarDQ f t x z ^ 2 ≤ ∫ u : ℝ in Icc (0 : ℝ) 1, (fderiv ℝ f (x + (u*t) • z) z)^2 := by
  let G : ℝ → ℝ := fun u ↦ fderiv ℝ f (x + (u*t) • z) z
  have c : Continuous G :=
    ((hf.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun u : ℝ ↦ x + (u*t) • z)).clm_apply continuous_const
  let η : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure η := ⟨by simp [η, Real.volume_Icc]⟩
  rw [scalarDQ_average hf x z ht]
  exact convexOn_real_sq_univ.map_integral_le (by fun_prop) isClosed_univ
    (Eventually.of_forall (fun _ ↦ mem_univ _))
    (c.integrableOn_Icc) ((c.pow 2).integrableOn_Icc)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem scalarDQ_integral_sq_le
    {μ : Measure E} [SigmaFinite μ] [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (z : E) {t : ℝ} (ht : t ≠ 0)
    (int : Integrable (fun x ↦ (fderiv ℝ f x z)^2) μ) :
    Integrable (fun x ↦ scalarDQ f t x z ^ 2) μ ∧
      (∫ x, scalarDQ f t x z ^ 2 ∂μ) ≤ ∫ x, (fderiv ℝ f x z)^2 ∂μ := by
  let η : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure η := ⟨by simp [η, Real.volume_Icc]⟩
  let G := fun x : E ↦ (fderiv ℝ f x z)^2
  let A := fun p : ℝ × E ↦ G (p.2 + (p.1*t) • z)
  have hcG : Continuous G := ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hcA : Continuous A := hcG.comp (by fun_prop : Continuous fun p : ℝ × E ↦ p.2 + (p.1*t) • z)
  have nonneg (p : ℝ × E) : 0 ≤ A p := sq_nonneg _
  have trans (u : ℝ) : MeasurePreserving (fun x : E ↦ x + (u*t) • z) μ μ :=
    measurePreserving_add_right μ ((u*t) • z)
  have hi (u : ℝ) : Integrable (fun x : E ↦ A (u,x)) μ :=
    ((trans u).integrable_comp hcG.aestronglyMeasurable).2 int
  have htrans (u : ℝ) : (∫ x, A (u,x) ∂μ) = ∫ x, G x ∂μ :=
    (trans u).integral_comp (measurableEmbedding_addRight ((u*t) • z)) G
  have hn (u : ℝ) : (∫ x, ‖A (u,x)‖ ∂μ) = ∫ x, G x ∂μ := by
    simpa only [Real.norm_of_nonneg (nonneg _)] using htrans u
  have hip : Integrable A (η.prod μ) := by
    apply (integrable_prod_iff hcA.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hi, ?_⟩
    simpa only [hn] using (integrable_const (μ := η) (∫ x, G x ∂μ))
  have his : Integrable (fun x : E ↦ ∫ u : ℝ, A (u,x) ∂η) μ :=
    hip.swap.integral_prod_left
  have iDQ : Integrable (fun x ↦ scalarDQ f t x z ^ 2) μ := by
    apply his.mono'
    · exact (((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).div_const t
        |>.pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact scalarDQ_sq_le_average_sq hf x z ht
  refine ⟨iDQ, ?_⟩
  calc
    _ ≤ ∫ x : E, (∫ u : ℝ, A (u,x) ∂η) ∂μ :=
      integral_mono iDQ his (fun x ↦ scalarDQ_sq_le_average_sq hf x z ht)
    _ = ∫ u : ℝ, (∫ x : E, A (u,x) ∂μ) ∂η := integral_integral_swap hip.swap
    _ = ∫ x, G x ∂μ := by
      simp [htrans]

#print axioms scalarDQ_average
#print axioms scalarDQ_sq_le_average_sq
#print axioms scalarDQ_integral_sq_le
end
end WassersteinHarmonicMapUniqueness
