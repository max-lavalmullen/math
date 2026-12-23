import MathProofs.WassersteinLabelPairingCauchy

/-! A space-time test on a finite slab is controlled by the two
integrated, nonnegative energy factors, not by pointwise bounds. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem slab_test_pairing_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D K g ψ : X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (iD : Integrable D μ) (iK : Integrable K μ)
    (nD : 0 ≤ᵐ[μ] D) (nK : 0 ≤ᵐ[μ] K)
    (mg : AEStronglyMeasurable g μ) (mψ : AEStronglyMeasurable ψ μ)
    (hg : ∀ᵐ x ∂μ, (g x)^2 ≤ D x*K x)
    (hψ : ∀ᵐ x ∂μ, |ψ x| ≤ B) :
    Integrable (fun x ↦ g x*ψ x) μ ∧
    (∫ x,g x*ψ x ∂μ)^2 ≤ B^2*(∫ x,D x ∂μ)*(∫ x,K x ∂μ) := by
  let F (x : X) := Real.sqrt (D x)
  let G (x : X) := Real.sqrt (K x)
  have eqD : (fun x ↦ (F x)^2) =ᵐ[μ] D :=
    nD.mono fun x hx ↦ Real.sq_sqrt hx
  have eqK : (fun x ↦ (G x)^2) =ᵐ[μ] K :=
    nK.mono fun x hx ↦ Real.sq_sqrt hx
  have mF : AEStronglyMeasurable F μ := Real.continuous_sqrt.comp_aestronglyMeasurable iD.aestronglyMeasurable
  have mG : AEStronglyMeasurable G μ := Real.continuous_sqrt.comp_aestronglyMeasurable iK.aestronglyMeasurable
  have lF := (memLp_two_iff_integrable_sq mF).mpr (iD.congr eqD.symm)
  have lG := (memLp_two_iff_integrable_sq mG).mpr (iK.congr eqK.symm)
  have ij : Integrable (fun x ↦ F x*G x) μ := lF.integrable_mul lG
  have pn (x : X) : 0 ≤ F x*G x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have bn : ∀ᵐ x ∂μ, ‖g x*ψ x‖ ≤ (F x*G x)*B := by
    filter_upwards [nD,hg,hψ] with x d b p
    rw [Real.norm_eq_abs,abs_mul]
    have W : |g x| ≤ F x*G x := by
      rw [show F x*G x = Real.sqrt (D x*K x) from (Real.sqrt_mul d _).symm]
      apply Real.le_sqrt_of_sq_le
      rwa [sq_abs]
    exact mul_le_mul W p (abs_nonneg _) (pn x)
  have it : Integrable (fun x ↦ g x*ψ x) μ := (ij.mul_const B).mono' (mg.mul mψ) bn
  refine ⟨it,?_⟩
  have E : |∫ x,g x*ψ x ∂μ| ≤ (∫ x,F x*G x ∂μ)*B := by
    calc
      _ ≤ ∫ x, ‖g x*ψ x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (F x*G x)*B ∂μ := integral_mono_ae it.norm (ij.mul_const B) bn
      _ = _ := integral_mul_const B _
  have pJ : 0 ≤ ∫ x,F x*G x ∂μ := integral_nonneg pn
  have Q := mul_le_mul E E (abs_nonneg _) (mul_nonneg pJ hB)
  simp only [← sq, sq_abs, mul_pow] at Q
  have C := integral_cauchy_schwarz_sq_real lF lG
  rw [integral_congr_ae eqD,integral_congr_ae eqK] at C
  calc
    _ ≤ (∫ x,F x*G x ∂μ)^2 * B^2 := Q
    _ ≤ ((∫ x,D x ∂μ)*(∫ x,K x ∂μ))*B^2 := mul_le_mul_of_nonneg_right C (sq_nonneg _)
    _ = _ := by ring

#print axioms slab_test_pairing_sq
end
end WassersteinHarmonicMapUniqueness
