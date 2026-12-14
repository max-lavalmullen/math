import MathProofs.WassersteinRigidMovingCapTest
import MathProofs.WassersteinNormalizedMovingCapDensity

/-! The full normalized local endpoint once the actual inner family is
placed in its common chart. Every test is on the prescribed ambient
harmonic measure; the support cutoff is not the cap indicator. -/
open Set Metric Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff NNReal InnerProductSpace ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒX" => (volume : Measure X)

set_option maxHeartbeats 2400000 in
theorem canonical_closed_cap_density_of_rigid_moving_family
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
    (μ σ : Measure E) [IsProbabilityMeasure μ] [IsFiniteMeasure σ] {W : Set E}
    {N S : ℝ} (N0 : 0 ≤ N) (S0 : 0 ≤ S)
    (supG : ∀ j, ∀ z ∈ D j ∩ closedBall y (32*r),
      ‖canonicalGreenCandidate (oD j) (κ j) ⟨p,pD j⟩ z‖ ≤
        N*r^(2-((d+1:ℕ):ℝ))*μ.real (closedBall y r))
    (hArea : σ.real (closedBall y r) ≤ S*r^(((d+1:ℕ):ℝ)-1))
    {g : X → ℝ} (gc : Continuous g)
    (hlim : ∀ x ∈ closedBall x₀ (16*r),
      Tendsto (fun j => rigidRellichGraph i T a (h j) x) atTop (𝓝 (rigidRellichGraph i T a g x)))
    {χ : E → ℝ} (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ)
    (χb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (χsub : tsupport χ ⊆ closedBall y (2*r)) (χone : ∀ x ∈ closedBall y r, χ x = 1)
    (subW : closedBall y r ⊆ W)
    [(cutoffBoundaryMeasure μ χ + σ.restrict W).WeaklyRegular]
    {k₀ : ℝ≥0} (k₀p : 0 < k₀)
    (surf : k₀ • (((ℒX).restrict (closedBall x₀ (16*r))).map (rigidRellichGraph i T a g)) ≤ σ.restrict W)
    (weak : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun j => ∫ z, f z ∂cutoffBoundaryMeasure (ambientHarmonicFiber (κ j) ⟨p,pD j⟩) χ)
        atTop (𝓝 (∫ z, f z ∂cutoffBoundaryMeasure μ χ))) :
    let A := canonicalSmoothCapBulkConstant (d+1) (L:ℝ)
    let C := (fundamentalFluxConstant (d+1))⁻¹
    let Q := ((C/Real.sqrt k₀)*(Real.sqrt ((A*(((4:ℝ)⁻¹)^3*4^(d+1)))*S)*N))
    ∃ (k : E → ℝ) (hk : MemLp k 2 (σ.restrict (closedBall y r))),
      ‖hk.toLp k‖*Real.sqrt (σ.real (closedBall y r)) ≤ Q*μ.real (closedBall y r) ∧
      ∀ J, MeasurableSet J → J ⊆ closedBall y r → μ.real J = ∫ x in J, k x ∂σ := by
  dsimp only
  let A := canonicalSmoothCapBulkConstant (d+1) (L:ℝ)
  let C := (fundamentalFluxConstant (d+1))⁻¹
  let B := N*r^(2-((d+1:ℕ):ℝ))*μ.real (closedBall y r)
  let F := rigidRellichGraph i T a g
  let Fj j := rigidRellichGraph i T a (h j)
  let β := (ℒX).restrict (closedBall x₀ (16*r))
  let μj j := ambientHarmonicFiber (κ j) ⟨p,pD j⟩
  haveI : ∀ j, IsProbabilityMeasure (μj j) := fun j => ambientHarmonicFiber_probability _ _
  haveI : IsFiniteMeasure β := ⟨by
    change ((ℒX).restrict (closedBall x₀ (16*r))) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have Fm : Measurable F := (rigidRellichGraph_continuous i T a gc).measurable
  have Fjm (j : ℕ) : Measurable (Fj j) := (rigidRellichGraph_continuous i T a (hs j).continuous).measurable
  have ht : ∀ᵐ x ∂β, Tendsto (fun j => Fj j x) atTop (𝓝 (F x)) :=
    (ae_restrict_mem isClosed_closedBall.measurableSet).mono hlim
  have hdual := canonical_rigid_moving_cap_tests oD bD neD ch R0 sub κ rep hd p pD s0 inside i T a h hs hl
    M hM x₀ r0 ty shapeSep B0 supG χsub
  exact normalized_closed_cap_density_of_smooth_moving_tests μj β Fm Fjm ht subW χs χc χb χone
    k₀p surf r0 (show (0:ℝ) < 4 by norm_num) (canonicalSmoothCapBulkConstant_pos _ _).le
    S0 N0 (inv_nonneg.mpr (fundamentalFluxConstant_pos hd).le) hArea weak hdual

#print axioms canonical_closed_cap_density_of_rigid_moving_family
end
end WassersteinHarmonicMapUniqueness
