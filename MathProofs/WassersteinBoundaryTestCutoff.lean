import MathProofs.WassersteinWideCapTestTransfer

/-! The cutoff harmonic measure agrees exactly with harmonic measure
on the cutoff plateau. Its integral is an ordinary weighted boundary
test. This permits weak convergence tests supported away from a pole
without integrating indicators on moving spheres. -/
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MeasurableSpace Y]

def cutoffBoundaryMeasure (μ : Measure Y) (χ : Y → ℝ) : Measure Y :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (χ x))

theorem cutoffBoundaryMeasure_le {μ : Measure Y} {χ : Y → ℝ}
    (χ1 : ∀ x, χ x ≤ 1) : cutoffBoundaryMeasure μ χ ≤ μ := by
  unfold cutoffBoundaryMeasure
  nth_rw 2 [← withDensity_one (μ:=μ)]
  apply withDensity_mono
  exact ae_of_all _ fun x ↦ (ENNReal.ofReal_le_ofReal (χ1 x)).trans_eq ENNReal.ofReal_one

theorem cutoffBoundaryMeasure_eq_on_plateau {μ : Measure Y} {χ : Y → ℝ}
    {J : Set Y} (Jm : MeasurableSet J) (χ1 : ∀ x ∈ J, χ x = 1) :
    (cutoffBoundaryMeasure μ χ) J = μ J := by
  rw [cutoffBoundaryMeasure,withDensity_apply _ Jm]
  have eq : (fun x ↦ ENNReal.ofReal (χ x)) =ᵐ[μ.restrict J] fun _ ↦ 1 := by
    filter_upwards [ae_restrict_mem Jm] with x hx
    simp [χ1 x hx]
  rw [lintegral_congr_ae eq,lintegral_const,one_mul,Measure.restrict_apply_univ]

theorem cutoffBoundaryMeasure_integral_eq {μ : Measure Y} {χ : Y → ℝ} (mχ : Measurable χ)
    (χ0 : ∀ x, 0 ≤ χ x) (f : Y → ℝ) :
    (∫ x, f x ∂cutoffBoundaryMeasure μ χ) = ∫ x, χ x*f x ∂μ := by
  unfold cutoffBoundaryMeasure
  rw [integral_withDensity_eq_integral_toReal_smul mχ.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (χ0 _),smul_eq_mul]

#print axioms cutoffBoundaryMeasure_eq_on_plateau
#print axioms cutoffBoundaryMeasure_integral_eq
end
end WassersteinHarmonicMapUniqueness
