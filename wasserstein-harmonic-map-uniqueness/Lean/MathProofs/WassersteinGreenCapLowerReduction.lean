import MathProofs.WassersteinCapTestLaplacian
import MathProofs.WassersteinGreenBoundaryRepresentation

/-! The lower Green comparison reduces to a local bound for the Green
function on the doubled cap. This theorem does not assume a pointwise
Poisson density or assert the missing boundary Carleson estimate. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1300000 in
theorem canonical_cap_mass_le_Green_sup_bound {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) (y : E) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (away : 2*r < dist (p:E) y)
    (bound : ∀ z ∈ Ω ∩ closedBall y (2*r), |canonicalGreenCandidate oΩ κ p z| ≤ M) :
    (ambientHarmonicFiber κ p).real (closedBall y r) ≤
      (fundamentalFluxConstant (d+1))⁻¹ *
        (M*r^(d+1-2)*(∫ x : E, |Δ (⇑(targetUnitBump E)) x| ∂ℒ)) := by
  let φ := capSmoothTest y r
  let Γ := canonicalGreenCandidate oΩ κ p
  have φs := capSmoothTest_smooth y r
  have φc := capSmoothTest_compact y hr
  have φS := capSmoothTest_tsupport y hr
  have out : (p:E) ∉ tsupport φ := fun h ↦ (not_le.mpr away) (φS h)
  let J := (Subtype.val : frontier Ω → E) ⁻¹' closedBall y r
  have Jm : MeasurableSet J := measurable_subtype_coe isClosed_closedBall.measurableSet
  have B : (ambientHarmonicFiber κ p).real (closedBall y r) =
      ∫ z : frontier Ω, J.indicator 1 z ∂κ p := by
    rw [integral_indicator_one Jm]
    unfold Measure.real ambientHarmonicFiber
    rw [Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet]
  have φm : Measurable (fun x : frontier Ω ↦ φ x) :=
    φs.continuous.measurable.comp measurable_subtype_coe
  have φI : Integrable (fun x : frontier Ω ↦ φ x) (κ p) :=
    Integrable.of_bound φm.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (capSmoothTest_nonneg y r x)]; exact capSmoothTest_le_one y r x)
  have mass : (ambientHarmonicFiber κ p).real (closedBall y r) ≤ ∫ z : frontier Ω, φ z ∂κ p := by
    rw [B]
    apply integral_mono ((integrable_const (1:ℝ)).indicator Jm) φI
    intro z
    by_cases H : z ∈ J
    · rw [indicator_of_mem H]
      change 1 ≤ capSmoothTest y r z
      rw [capSmoothTest_one y hr (show (z:E) ∈ closedBall y r from H)]
    · rw [indicator_of_notMem H]
      exact capSmoothTest_nonneg y r z
  have C0 : 0 ≤ (fundamentalFluxConstant (d+1))⁻¹ := inv_nonneg.mpr (fundamentalFluxConstant_pos hd).le
  have H := canonical_boundary_integral_via_Green_away_from_support oΩ hR sub κ rep hd p φs φc out
  refine mass.trans ?_
  rw [H]
  apply mul_le_mul_of_nonneg_left _ C0
  have Iφ : Integrable (fun x : E ↦ |Δ φ x|) ℒ :=
    ((smooth_laplacian_continuous φs).abs).integrable_of_hasCompactSupport
      ((smooth_laplacian_compact φc).comp_left (g:=abs) abs_zero)
  have j : ∀ᵐ x : E ∂(ℒ).restrict Ω, ‖Γ x*Δ φ x‖ ≤ M*|Δ φ x| := by
    filter_upwards [ae_restrict_mem oΩ.measurableSet] with x hx
    by_cases hx' : x ∈ closedBall y (2*r)
    · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (bound x ⟨hx,hx'⟩) (abs_nonneg _)
    · have z : Δ φ x = 0 := ambient_laplacian_eq_zero_off_tsupport (fun h ↦ hx' (φS h))
      simp [z]
  calc
    _ ≤ ‖∫ x in Ω, Γ x*Δ φ x ∂ℒ‖ := Real.le_norm_self _
    _ ≤ ∫ x in Ω, M*|Δ φ x| ∂ℒ :=
      norm_integral_le_of_norm_le (Iφ.integrableOn.const_mul M) j
    _ ≤ ∫ x, M*|Δ φ x| ∂ℒ :=
      setIntegral_le_integral (Iφ.const_mul M) (ae_of_all _ fun _ ↦ mul_nonneg hM (abs_nonneg _))
    _ = _ := by rw [integral_const_mul,capSmoothTest_laplacian_L1_scale hd y hr,← mul_assoc]

#print axioms canonical_cap_mass_le_Green_sup_bound
end
end WassersteinHarmonicMapUniqueness
