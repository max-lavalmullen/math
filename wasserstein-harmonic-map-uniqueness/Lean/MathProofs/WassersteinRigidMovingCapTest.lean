import MathProofs.WassersteinCanonicalRigidSupCapDual
import MathProofs.WassersteinMovingPhysicalCapGeometry

/-! Evaluate the exact smooth moving-cap tests, keeping one fixed
target cap, one fixed projected base, and the Green upper bound
measured against the target cap's original harmonic mass. -/
open Set Metric Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff NNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒX" => (volume : Measure X)

set_option maxHeartbeats 2350000 in
theorem canonical_rigid_moving_cap_tests
    {D : ℕ → Set E} (oD : ∀ j, IsOpen (D j)) (bD : ∀ j, Bornology.IsBounded (D j))
    (neD : ∀ j, (D j)ᶜ.Nonempty) (ch : ∀ j, HasRigidLipschitzBoundaryCharts (D j))
    {R : ℝ} (R0 : 0 ≤ R) (sub : ∀ j, D j ⊆ closedBall 0 R)
    (κ : ∀ j, Kernel (D j) (frontier (D j))) [∀ j, IsMarkovKernel (κ j)]
    (rep : ∀ j, CanonicalWeakLiftKernel (κ j)) (hd : 2 ≤ d+1)
    (p : E) (pD : ∀ j, p ∈ D j) {s : ℝ} (s0 : 0 < s) (inside : ∀ j, closedBall p s ⊆ D j)
    (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
    (h : ℕ → X → ℝ) (hs : ∀ j, ContDiff ℝ ∞ (h j))
    {L : ℝ≥0} (hl : ∀ j, LipschitzWith L (h j))
    (M : ℕ → ℝ≥0) (hM : ∀ j, LipschitzWith (M j) (fderiv ℝ (h j)))
    (x₀ : X) {y : E} {r : ℝ} (r0 : 0 < r)
    (ty : Tendsto (fun j => rigidRellichGraph i T a (h j) x₀) atTop (𝓝 y))
    (shapeSep : ∀ᶠ j in atTop,
      (∀ z ∈ ball (rigidRellichGraph i T a (h j) x₀) (3*((L:ℝ)+2)*(64*r)),
        z ∈ D j ↔ z ∈ (sobRigidHomeomorph T a) '' rellichSmoothEpigraph i (h j)) ∧
      Disjoint (ball (rigidRellichGraph i T a (h j) x₀) (3*((L:ℝ)+2)*(64*r))) (closedBall p s))
    {B : ℝ} (B0 : 0 ≤ B)
    (supG : ∀ j, ∀ z ∈ D j ∩ closedBall y (32*r),
      ‖canonicalGreenCandidate (oD j) (κ j) ⟨p,pD j⟩ z‖ ≤ B)
    {χ : E → ℝ} (χsub : tsupport χ ⊆ closedBall y (2*r)) :
    ∀ᶠ j in atTop, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ tsupport χ →
      (∫ z, f z ∂ambientHarmonicFiber (κ j) ⟨p,pD j⟩) ≤
        (fundamentalFluxConstant (d+1))⁻¹ *
          Real.sqrt (canonicalSmoothCapBulkConstant (d+1) (L:ℝ)*(B^2*(((4*r)⁻¹)^3*(4*r)^(d+1)))) *
        Real.sqrt (∫ x in closedBall x₀ (16*r), (f (rigidRellichGraph i T a (h j) x))^2 ∂ℒX) := by
  filter_upwards [shapeSep,moving_physical_cap_nesting ty r0] with j H G
  intro f fs fc subf
  have sup' (z : E) (hz : z ∈ D j ∩ closedBall (rigidRellichGraph i T a (h j) x₀) (4*(4*r))) :
      ‖canonicalGreenCandidate (oD j) (κ j) ⟨p,pD j⟩ z‖ ≤ B := by
    apply supG j z ⟨hz.1,G.2.1 ?_⟩
    have h := hz.2
    rwa [show 4*(4*r) = 16*r by ring] at h
  have eq := canonical_rigid_smooth_cap_dual_from_Green_sup (oD j) (bD j) (neD j) (ch j)
    R0 (sub j) (κ j) (rep j) hd ⟨p,pD j⟩ s0 (inside j)
    i T a (hs j) (hl j) (hM j) x₀ (show 0 < 64*r by positivity)
    H.1 H.2 (show 0 < 4*r by positivity)
    (show 16*(4*r) ≤ 64*r by linarith) B0 sup' f fs fc ((subf.trans χsub).trans G.1)
  rw [show 64*r/4 = 16*r by ring] at eq
  simpa only [mul_assoc] using eq

#print axioms canonical_rigid_moving_cap_tests
end
end WassersteinHarmonicMapUniqueness
