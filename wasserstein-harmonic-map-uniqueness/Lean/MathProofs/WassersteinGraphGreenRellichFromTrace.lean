import MathProofs.WassersteinLocalizedGreenRellichFields
import MathProofs.WassersteinGraphFluxFromInteriorTrace
import MathProofs.WassersteinGreenBoundaryRepresentation

/-! Local projected Green identity and Rellich estimate from strong boundary
trace moments, not a smooth Green extension. -/
open Set Filter Metric MeasureTheory ProbabilityTheory MeasureTheory.Measure InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem epigraph_green_test_of_inward_trace (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ 2 g)
    {u f : E → ℝ} (fs : ContDiff ℝ 2 f) (fc : HasCompactSupport f)
    (us : ∀ x ∈ rellichSmoothEpigraph i g ∩ tsupport f, ContDiffAt ℝ 2 u x)
    (harm : ∀ x ∈ rellichSmoothEpigraph i g ∩ tsupport f, Δ u x = 0)
    (fi : IntegrableOn (fun x => u x * Δ f x) (rellichSmoothEpigraph i g) ℒ)
    {a : ℝ} (trace : Tendsto (fun t : ℝ => ∫ x : X, (flatPhysicalFlux i g (greenTestField u f) (x,t)).2)
      (𝓝[>] (0:ℝ)) (𝓝 (-a))) :
    (∫ x in rellichSmoothEpigraph i g, u x * Δ f x ∂ℒ) = a := by
  let D := rellichSmoothEpigraph i g
  have mD : MeasurableSet D := ((isOpen_lt (gs.continuous.comp continuous_fst) continuous_snd).preimage
    (rellichVerticalSplit i).symm.continuous).measurableSet
  have F : (sourceTraceDivergence (greenTestField u f)) =ᵐ[(ℒ).restrict D] (fun x => u x * Δ f x) :=
    (ae_restrict_mem mD).mono fun x hx => greenTestField_divergence_on_harmonic fs us harm x hx
  have I := epigraph_divergence_from_inward_trace i gs (greenTestField_local_smooth fs us)
    (greenTestField_compact fc) (fi.congr F.symm) trace
  rw [integral_congr_ae F,neg_neg] at I
  exact I

set_option maxHeartbeats 1550000 in
theorem canonical_boundary_patch_green_inward_trace {Ω : Set E} (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (κ : Kernel Ω (frontier Ω)) [IsMarkovKernel κ] (rep : CanonicalWeakLiftKernel κ)
    (hd : 2 ≤ d+1) (p : Ω) (i : Fin (d+1))
    {g : X → ℝ} {f : E → ℝ} (gs : ContDiff ℝ 2 g)
    (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f) (away : (p:E) ∉ tsupport f)
    (shape : ∀ x ∈ tsupport f, x ∈ Ω ↔ x ∈ rellichSmoothEpigraph i g)
    (fi : IntegrableOn (fun x => canonicalGreenCandidate oΩ κ p x * Δ f x)
      (rellichSmoothEpigraph i g) ℒ)
    (us : ∀ x ∈ rellichSmoothEpigraph i g ∩ tsupport f,
      ContDiffAt ℝ 2 (canonicalGreenCandidate oΩ κ p) x)
    (harm : ∀ x ∈ rellichSmoothEpigraph i g ∩ tsupport f, Δ (canonicalGreenCandidate oΩ κ p) x = 0)
    {a : ℝ} (trace : Tendsto (fun t : ℝ => ∫ x : X, (flatPhysicalFlux i g
      (greenTestField (canonicalGreenCandidate oΩ κ p) f) (x,t)).2)
      (𝓝[>] (0:ℝ)) (𝓝 (-a))) :
    (∫ y : frontier Ω, f y ∂κ p) = (fundamentalFluxConstant (d+1))⁻¹*a := by
  let D := rellichSmoothEpigraph i g
  let u := canonicalGreenCandidate oΩ κ p
  have s : MeasurableSet (tsupport f) := isClosed_tsupport f |>.measurableSet
  have I (A : Set E) : (∫ x in A, u x*Δ f x ∂ℒ) =
      ∫ x in A ∩ tsupport f, u x*Δ f x ∂ℒ := by
    symm
    rw [inter_comm A, ← Measure.restrict_restrict s]
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    exact ae_of_all _ (fun x hx => by simp [ambient_laplacian_eq_zero_off_tsupport hx])
  have H : Ω ∩ tsupport f = D ∩ tsupport f := by
    ext x
    exact ⟨fun h => ⟨(shape x h.2).mp h.1,h.2⟩,fun h => ⟨(shape x h.2).mpr h.1,h.2⟩⟩
  have J : (∫ x in Ω, u x*Δ f x ∂ℒ) = (∫ x in D, u x*Δ f x ∂ℒ) := by rw [I Ω,I D,H]
  rw [canonical_boundary_integral_via_Green_away_from_support oΩ hR sub κ rep hd p fs fc away, J]
  rw [epigraph_green_test_of_inward_trace i gs ((contDiff_infty.mp fs) 2) fc us harm fi trace]

theorem epigraph_rellich_estimate_of_inward_trace (i : Fin (d+1)) {g : X → ℝ} (gs : ContDiff ℝ 2 g)
    {u χ : E → ℝ} (cs : ContDiff ℝ 1 χ) (cc : HasCompactSupport χ)
    (us : ∀ x ∈ rellichSmoothEpigraph i g ∩ tsupport χ, ContDiffAt ℝ 2 u x)
    (harm : ∀ x ∈ rellichSmoothEpigraph i g ∩ tsupport χ, Δ u x = 0) (b : E)
    (fi : IntegrableOn (fun x => 3*‖b‖*‖fderiv ℝ χ x‖*‖gradient u x‖^2) (rellichSmoothEpigraph i g) ℒ)
    (Fm : AEStronglyMeasurable (sourceTraceDivergence (cutoffRellichField u χ b))
      ((ℒ).restrict (rellichSmoothEpigraph i g)))
    {a : ℝ} (trace : Tendsto (fun t : ℝ => ∫ x : X, (flatPhysicalFlux i g
      (cutoffRellichField u χ b) (x,t)).2) (𝓝[>] (0:ℝ)) (𝓝 (-a))) :
    a ≤ ∫ x in rellichSmoothEpigraph i g, 3*‖b‖*‖fderiv ℝ χ x‖*‖gradient u x‖^2 ∂ℒ := by
  let D := rellichSmoothEpigraph i g
  have mD : MeasurableSet D := ((isOpen_lt (gs.continuous.comp continuous_fst) continuous_snd).preimage
    (rellichVerticalSplit i).symm.continuous).measurableSet
  let F := cutoffRellichField u χ b
  have bd : ∀ᵐ x ∂((ℒ).restrict D), ‖sourceTraceDivergence F x‖ ≤
      3*‖b‖*‖fderiv ℝ χ x‖*‖gradient u x‖^2 :=
    (ae_restrict_mem mD).mono fun x hx => cutoffRellichField_divergence_norm cs us harm b x hx
  have HI := fi.mono' Fm bd
  have H := epigraph_divergence_from_inward_trace i gs (cutoffRellichField_local_smooth cs us b)
    (cutoffRellichField_compact b cc) HI trace
  rw [neg_neg] at H
  rw [← H]
  exact integral_mono_ae HI fi (bd.mono fun x h => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h))

#print axioms canonical_boundary_patch_green_inward_trace
#print axioms epigraph_rellich_estimate_of_inward_trace
end
end WassersteinHarmonicMapUniqueness
