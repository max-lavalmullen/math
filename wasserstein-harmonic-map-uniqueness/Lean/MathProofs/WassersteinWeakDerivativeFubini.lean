import MathProofs.WassersteinWeakEntropyChain
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating weak directional derivatives over the observation
coordinate, on genuine compact source tests. The integrability
conditions are stated on the actual joint integrands. -/
open MeasureTheory Set Filter
open scoped ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {Z : Type*} [MeasurableSpace Z]

theorem weakDirectionalDerivative_integral_slices {μ : Measure E} {ν : Measure Z}
    [SigmaFinite μ] [SigmaFinite ν] {U : Set E} (e : E)
    (B B' : E → Z → ℝ) (w : Z → ℝ)
    (h : ∀ᵐ z ∂ν, weakDirectionalDerivative μ U e (fun x ↦ B x z) (fun x ↦ B' x z))
    (iL : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Integrable (fun p : E × Z ↦ B p.1 p.2 * w p.2 * fderiv ℝ ψ p.1 e) (μ.prod ν))
    (iR : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Integrable (fun p : E × Z ↦ B' p.1 p.2 * w p.2 * ψ p.1) (μ.prod ν)) :
    weakDirectionalDerivative μ U e
      (fun x ↦ ∫ z, B x z * w z ∂ν) (fun x ↦ ∫ z, B' x z * w z ∂ν) := by
  intro ψ hψ hc hd
  let L (p : E × Z) := B p.1 p.2 * w p.2 * fderiv ℝ ψ p.1 e
  let R (p : E × Z) := B' p.1 p.2 * w p.2 * ψ p.1
  have I : Integrable L (μ.prod ν) := iL ψ hψ hc hd
  have J : Integrable R (μ.prod ν) := iR ψ hψ hc hd
  simp_rw [← integral_mul_const]
  change (∫ x, ∫ z, L (x,z) ∂ν ∂μ) = -(∫ x, ∫ z, R (x,z) ∂ν ∂μ)
  have IL : (∫ x, ∫ z, L (x,z) ∂ν ∂μ) = ∫ z, ∫ x, L (x,z) ∂μ ∂ν := integral_integral_swap I
  have IR : (∫ x, ∫ z, R (x,z) ∂ν ∂μ) = ∫ z, ∫ x, R (x,z) ∂μ ∂ν := integral_integral_swap J
  rw [IL,IR,← integral_neg]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  have T := hz ψ hψ hc hd
  change (∫ x, B x z * w z * fderiv ℝ ψ x e ∂μ) = -(∫ x, B' x z * w z * ψ x ∂μ)
  simp_rw [mul_right_comm _ (w z),integral_mul_const,T,neg_mul]

theorem weakDirectionalDerivative_integrate_joint_L1
    [TopologicalSpace Z] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} {ν : Measure Z}
    [SigmaFinite μ] [SigmaFinite ν] {U : Set E} (e : E)
    (B B' : E → Z → ℝ)
    (h : ∀ᵐ z ∂ν, weakDirectionalDerivative μ U e (fun x ↦ B x z) (fun x ↦ B' x z))
    (IB : Integrable (Function.uncurry B) (μ.prod ν))
    (IB' : Integrable (Function.uncurry B') (μ.prod ν)) :
    weakDirectionalDerivative μ U e (fun x ↦ ∫ z, B x z ∂ν) (fun x ↦ ∫ z, B' x z ∂ν) := by
  have HH := weakDirectionalDerivative_integral_slices e B B' (fun _ ↦ 1) h
  have integrable_mul_fst (A : E × Z → ℝ) (IA : Integrable A (μ.prod ν))
      (f : E → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
      Integrable (fun p ↦ A p * f p.1) (μ.prod ν) := by
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
    refine (IA.norm.mul_const C).mono' (IA.aestronglyMeasurable.mul
      (hf.measurable.comp measurable_fst).aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
    change ‖A p*f p.1‖ ≤ ‖A p‖*C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have H1 : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Integrable (fun p : E × Z ↦ B p.1 p.2 * (1:ℝ) * fderiv ℝ ψ p.1 e) (μ.prod ν) := by
    intro ψ hψ hc hs
    have d : Continuous (fun x ↦ fderiv ℝ ψ x e) :=
      (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hψ.continuous_fderiv (by simp))
    simpa only [mul_one] using integrable_mul_fst _ IB _ d (hc.fderiv_apply ℝ e)
  have H2 : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Integrable (fun p : E × Z ↦ B' p.1 p.2 * (1:ℝ) * ψ p.1) (μ.prod ν) := by
    intro ψ hψ hc hs
    simpa only [mul_one] using integrable_mul_fst _ IB' _ hψ.continuous hc
  simpa only [mul_one] using HH H1 H2

#print axioms weakDirectionalDerivative_integrate_joint_L1
#print axioms weakDirectionalDerivative_integral_slices
end
end WassersteinHarmonicMapUniqueness
