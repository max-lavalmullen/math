import MathProofs.WassersteinWeakGraphCutoff
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A weak pair can be localized to a different open set whenever the
cutoff support meets that set only where the original identity holds. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem weakDirectionalDerivative_chart_cutoff
    {Ω D : Set E} {f g χ : E → ℝ} {z : E}
    (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (h : weakDirectionalDerivative μ Ω z f g)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ∩ D ⊆ Ω) :
    weakDirectionalDerivative μ D z (fun x ↦ χ x * f x)
      (fun x ↦ χ x * g x + fderiv ℝ χ x z * f x) := by
  intro ψ hψ hψc hψD
  let dχ (x : E) := fderiv ℝ χ x z
  let dψ (x : E) := fderiv ℝ ψ x z
  have hP : ContDiff ℝ ∞ (χ*ψ) := hχ.mul hψ
  have hcP : HasCompactSupport (χ*ψ) := hχc.mul_right
  have hsP : tsupport (χ*ψ) ⊆ Ω :=
    (subset_inter tsupport_mul_subset_left (tsupport_mul_subset_right.trans hψD)).trans hχΩ
  have dP (x : E) : fderiv ℝ (χ*ψ) x z = dχ x * ψ x + χ x * dψ x := by
    rw [fderiv_mul ((hχ.differentiable (by simp)) x) ((hψ.differentiable (by simp)) x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    dsimp [dχ,dψ]
    ring
  have cχ : Continuous dχ := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have cψ : Continuous dψ := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have P : Integrable (fun x ↦ f x * (dχ x * ψ x)) μ :=
    by simpa only [smul_eq_mul, mul_comm (f _)] using
      hf.integrable_smul_left_of_hasCompactSupport (cχ.mul hψ.continuous) hψc.mul_left
  have Q : Integrable (fun x ↦ f x * (χ x * dψ x)) μ :=
    by simpa only [smul_eq_mul, mul_comm (f _)] using
      hf.integrable_smul_left_of_hasCompactSupport (hχ.continuous.mul cψ) hχc.mul_right
  have R : Integrable (fun x ↦ g x * (χ x * ψ x)) μ :=
    by simpa only [smul_eq_mul, mul_comm (g _), Pi.mul_apply] using
      hg.integrable_smul_left_of_hasCompactSupport hP.continuous hcP
  have HH := h (χ*ψ) hP hcP hsP
  simp_rw [dP, mul_add] at HH
  rw [integral_add P Q] at HH
  have he₁ (x : E) : χ x * f x * dψ x = f x * (χ x * dψ x) := by ring
  have he₂ (x : E) : (χ x * g x + dχ x * f x) * ψ x =
      g x * (χ x * ψ x) + f x * (dχ x * ψ x) := by ring
  change (∫ x, χ x * f x * dψ x ∂μ) = -(∫ x, (χ x * g x + dχ x * f x) * ψ x ∂μ)
  simp_rw [he₁, he₂]
  rw [integral_add R P]
  change _ = -(∫ x, g x * (χ x * ψ x) ∂μ) at HH
  linarith

#print axioms weakDirectionalDerivative_chart_cutoff
end
end WassersteinHarmonicMapUniqueness
