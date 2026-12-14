import MathProofs.WassersteinWeakDerivativeMollification
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth multipliers in a local weak derivative; only the test has to
be compactly supported. -/
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem weakDirectionalDerivative_smooth_multiplier
    {Ω : Set E} {f g χ : E → ℝ} {z : E}
    (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (h : weakDirectionalDerivative μ Ω z f g)
    (hχ : ContDiff ℝ ∞ χ) :
    weakDirectionalDerivative μ Ω z (fun x ↦ χ x * f x)
      (fun x ↦ χ x * g x + fderiv ℝ χ x z * f x) := by
  intro ψ hψ hψc hψΩ
  let dχ (x : E) := fderiv ℝ χ x z
  let dψ (x : E) := fderiv ℝ ψ x z
  have hP : ContDiff ℝ ∞ (χ*ψ) := hχ.mul hψ
  have hcP : HasCompactSupport (χ*ψ) := hψc.mul_left
  have hsP : tsupport (χ*ψ) ⊆ Ω := tsupport_mul_subset_right.trans hψΩ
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
      hf.integrable_smul_left_of_hasCompactSupport (hχ.continuous.mul cψ) (hψc.fderiv_apply ℝ z).mul_left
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

theorem weakDirectionalDerivative_add_local
    {Ω : Set E} {f g f' g' : E → ℝ} {z : E}
    (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ)
    (hf' : LocallyIntegrable f' μ) (hg' : LocallyIntegrable g' μ)
    (h1 : weakDirectionalDerivative μ Ω z f f')
    (h2 : weakDirectionalDerivative μ Ω z g g') :
    weakDirectionalDerivative μ Ω z (f+g) (f'+g') := by
  intro ψ ps pc pΩ
  have q1 := h1 ψ ps pc pΩ
  have q2 := h2 ψ ps pc pΩ
  let dψ : E → ℝ := fun x => fderiv ℝ ψ x z
  have ds : Continuous dψ := (ps.continuous_fderiv (by simp)).clm_apply continuous_const
  have dc : HasCompactSupport dψ := pc.fderiv_apply ℝ z
  have au : Integrable (fun x => f x * dψ x) μ := by
    simpa only [smul_eq_mul,mul_comm (f _)] using hf.integrable_smul_left_of_hasCompactSupport ds dc
  have bu : Integrable (fun x => g x * dψ x) μ := by
    simpa only [smul_eq_mul,mul_comm (g _)] using hg.integrable_smul_left_of_hasCompactSupport ds dc
  have av : Integrable (fun x => f' x * ψ x) μ := by
    simpa only [smul_eq_mul,mul_comm (f' _)] using hf'.integrable_smul_left_of_hasCompactSupport ps.continuous pc
  have bv : Integrable (fun x => g' x * ψ x) μ := by
    simpa only [smul_eq_mul,mul_comm (g' _)] using hg'.integrable_smul_left_of_hasCompactSupport ps.continuous pc
  simp only [Pi.add_apply,add_mul]
  change (∫ x, f x*dψ x + g x*dψ x ∂μ) = -(∫ x, f' x*ψ x + g' x*ψ x ∂μ)
  rw [integral_add au bu,integral_add av bv]
  exact by linarith only [q1,q2]

#print axioms weakDirectionalDerivative_smooth_multiplier
#print axioms weakDirectionalDerivative_add_local
end
end WassersteinHarmonicMapUniqueness
