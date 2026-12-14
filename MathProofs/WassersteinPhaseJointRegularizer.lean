import MathProofs.WassersteinPhaseBilinearRegularity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A product time-space bump smooths the actual phase-law flux jointly
and keeps the same uniform compact spatial support at every time. -/
open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "Y" => (Fin q → ℝ)
local notation "P" => (ℝ × Y)

theorem phase_product_kernel_hasCompactSupport
    {η : ℝ → ℝ} (hη : HasCompactSupport η) {χ : Y → ℝ} (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun p : P ↦ η p.1 * χ p.2) := by
  apply (hη.prod hχ).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hη.isClosed.prod hχ.isClosed)
  intro p hp
  have hn : η p.1 * χ p.2 ≠ 0 := hp
  exact ⟨subset_closure (left_ne_zero_of_mul hn), subset_closure (right_ne_zero_of_mul hn)⟩

theorem phase_product_regularizer_contDiff (ρ : Measure P)
    {v : P → H} (iv : Integrable v ρ)
    {η : ℝ → ℝ} (ηs : ContDiff ℝ ∞ η) (ηc : HasCompactSupport η)
    {χ : Y → ℝ} (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ) :
    ContDiff ℝ ∞ (fun x : P ↦ ∫ p, (η (x.1-p.1) * χ (x.2-p.2)) • v p ∂ρ) := by
  let g : P → ℝ := fun p ↦ η p.1 * χ p.2
  have hg : ContDiff ℝ ∞ g := (ηs.comp contDiff_fst).mul (χs.comp contDiff_snd)
  exact phase_bilinear_regularizer_contDiff_infty ρ measurable_id iv
    ((lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).flip) hg
    (phase_product_kernel_hasCompactSupport ηc χc)

theorem phase_product_regularizer_support (ρ : Measure P)
    {v : P → H} {K : Set Y} (hK : IsCompact K) (hρ : ∀ᵐ p ∂ρ, p.2 ∈ K)
    (η : ℝ → ℝ) {χ : Y → ℝ} (χc : HasCompactSupport χ) :
    ∃ C : Set Y, IsCompact C ∧ ∀ t, tsupport
      (fun z ↦ ∫ p, (η (t-p.1) * χ (z-p.2)) • v p ∂ρ) ⊆ C := by
  let C := (fun p : Y × Y ↦ p.1+p.2) '' (K ×ˢ tsupport χ)
  have cC : IsCompact C := (hK.prod χc).image (continuous_fst.add continuous_snd)
  refine ⟨C,cC,fun t ↦ closure_minimal ?_ cC.isClosed⟩
  intro z hz
  by_contra hz'
  apply hz
  rw [← integral_zero P H]
  apply integral_congr_ae
  filter_upwards [hρ] with p hp
  have hp' : z-p.2 ∉ tsupport χ := fun he ↦
    hz' ⟨(p.2,z-p.2),⟨hp,he⟩,by change p.2 + (z-p.2) = z; abel⟩
  have zero : χ (z-p.2) = 0 := by
    by_contra hz0
    exact hp' (subset_closure hz0)
  rw [zero,mul_zero,zero_smul]

#print axioms phase_product_kernel_hasCompactSupport
#print axioms phase_product_regularizer_contDiff
#print axioms phase_product_regularizer_support
end
end WassersteinHarmonicMapUniqueness
