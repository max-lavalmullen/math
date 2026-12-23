import MathProofs.WassersteinSmoothRellichBulkBound
import MathProofs.WassersteinWeightedFluxTestBound

/-! The smooth, unnormalized flux has a uniform projected L² estimate.
    This step involves no convergence of surface Jacobians. -/
open Set Filter Metric MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

theorem compactSupport_rellichGraph_comp (i : Fin (d+1)) {g : X → ℝ} {f : E → ℝ}
    (fc : HasCompactSupport f) : HasCompactSupport (f ∘ rellichGraphPoint i g) := by
  let P : E → X := fun z ↦ ((rellichVerticalSplit i).symm z).1
  have pC : Continuous P := continuous_fst.comp (rellichVerticalSplit i).symm.continuous
  apply (fc.isCompact.image pC).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (fc.isCompact.image pC).isClosed
  intro x hx
  have q : rellichGraphPoint i g x ∈ tsupport f := subset_tsupport f hx
  exact ⟨rellichGraphPoint i g x,q,by simp [P,rellichGraphPoint]⟩

set_option maxHeartbeats 1600000 in
theorem smooth_rellich_projected_flux_L2_bound (i : Fin (d+1))
    {g : X → ℝ} {u χ ψ : E → ℝ} (gs : ContDiff ℝ 2 g) (us : ContDiff ℝ 2 u)
    (χs : ContDiff ℝ 1 χ) (χc : HasCompactSupport χ) (χ0 : ∀ z, 0 ≤ χ z)
    (ψs : ContDiff ℝ 1 ψ) (ψc : HasCompactSupport ψ)
    (zero_graph : ∀ y : X, u (rellichGraphPoint i g y) = 0)
    (χharm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport χ, Δ u z = 0)
    (ψharm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport ψ, Δ u z = 0)
    {L C : ℝ} (L0 : 0 ≤ L) (slope : ∀ x, ‖gradient g x‖ ≤ L)
    (C0 : 0 ≤ C) (nested : ∀ z : E, ‖fderiv ℝ χ z‖ ≤ C*ψ z^2) :
    (∫ x : X, χ (rellichGraphPoint i g x) *
      (-inner ℝ (gradient u (rellichGraphPoint i g x)) (rellichGraphOutward i g x))^2) ≤
      ((1+L^2)*(12*C))*(∫ z in rellichSmoothEpigraph i g, u z^2*‖fderiv ℝ ψ z‖^2 ∂ℒ) := by
  let P := rellichGraphPoint i g
  let K (x : X) := -inner ℝ (gradient u (P x)) (rellichGraphOutward i g x)
  have Pc : Continuous P := (rellichVerticalSplit i).continuous.comp (continuous_id.prodMk gs.continuous)
  have Gu := (sourceGradient_contDiff_one us).continuous
  have Gg := (sourceGradient_contDiff_one gs).continuous
  have Nc : Continuous (rellichGraphOutward i g) :=
    (rellichVerticalSplit i).continuous.comp (Gg.prodMk continuous_const)
  have Kc : Continuous K := ((Gu.comp Pc).inner Nc).neg
  have J : (∫ x : X, χ (P x)*K x^2) ≤
      ∫ x : X, (1+L^2)*(χ (P x)*‖gradient u (P x)‖^2) := by
    apply integral_mono
    · exact ((χs.continuous.comp Pc).mul (Kc.pow 2)).integrable_of_hasCompactSupport
        ((compactSupport_rellichGraph_comp i χc).mul_right)
    · exact (continuous_const.mul ((χs.continuous.comp Pc).mul ((Gu.comp Pc).norm.pow 2))).integrable_of_hasCompactSupport
        (compactSupport_rellichGraph_comp i χc).mul_right.mul_left
    · intro x
      have xbd := rellichGraphOutward_inner_sq_le i x (gradient u (P x)) L0 (slope x)
      calc
        _ ≤ χ (P x)*((1+L^2)*‖gradient u (P x)‖^2) :=
          mul_le_mul_of_nonneg_left (by simpa [K] using xbd) (χ0 _)
        _ = _ := by ring
  rw [integral_const_mul] at J
  have H := smooth_epigraph_rellich_caccioppoli i gs us χs χc ψs ψc
    zero_graph χharm ψharm C0 nested
  exact J.trans ((mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 1+L^2)).trans_eq (by ring))

theorem smooth_rellich_test_bound_of_bulk (i : Fin (d+1))
    {g : X → ℝ} {u χ ψ f : E → ℝ} (gs : ContDiff ℝ 2 g) (us : ContDiff ℝ 2 u)
    (χs : ContDiff ℝ 1 χ) (χc : HasCompactSupport χ) (χ0 : ∀ z, 0 ≤ χ z)
    (ψs : ContDiff ℝ 1 ψ) (ψc : HasCompactSupport ψ)
    (zero_graph : ∀ y : X, u (rellichGraphPoint i g y) = 0)
    (χharm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport χ, Δ u z = 0)
    (ψharm : ∀ z ∈ rellichSmoothEpigraph i g ∩ tsupport ψ, Δ u z = 0)
    {L C B : ℝ} (L0 : 0 ≤ L) (slope : ∀ x, ‖gradient g x‖ ≤ L)
    (C0 : 0 ≤ C) (nested : ∀ z : E, ‖fderiv ℝ χ z‖ ≤ C*ψ z^2)
    (fc : Continuous f) (fk : HasCompactSupport f)
    (one : ∀ z, f z ≠ 0 → χ z = 1) (B0 : 0 ≤ B)
    (bulk : ((1+L^2)*(12*C))*(∫ z in rellichSmoothEpigraph i g,
      u z^2*‖fderiv ℝ ψ z‖^2 ∂ℒ) ≤ B^2) :
    (∫ x : X, f (rellichGraphPoint i g x) *
      (-inner ℝ (gradient u (rellichGraphPoint i g x)) (rellichGraphOutward i g x))) ≤
      B*Real.sqrt (∫ x : X, (f (rellichGraphPoint i g x))^2) := by
  let P := rellichGraphPoint i g
  let K (x : X) := -inner ℝ (gradient u (P x)) (rellichGraphOutward i g x)
  have Pc : Continuous P := (rellichVerticalSplit i).continuous.comp (continuous_id.prodMk gs.continuous)
  have Gu := (sourceGradient_contDiff_one us).continuous
  have Gg := (sourceGradient_contDiff_one gs).continuous
  have Nc : Continuous (rellichGraphOutward i g) :=
    (rellichVerticalSplit i).continuous.comp (Gg.prodMk continuous_const)
  have Kc : Continuous K := ((Gu.comp Pc).inner Nc).neg
  have Fc : MemLp (fun x => f (P x)) 2 (volume : Measure X) :=
    (fc.comp Pc).memLp_of_hasCompactSupport (compactSupport_rellichGraph_comp i fk)
  have χK : Integrable (fun x => χ (P x)*K x^2) (volume : Measure X) :=
    ((χs.continuous.comp Pc).mul (Kc.pow 2)).integrable_of_hasCompactSupport
      (compactSupport_rellichGraph_comp i χc).mul_right
  have H := smooth_rellich_projected_flux_L2_bound i gs us χs χc χ0 ψs ψc
    zero_graph χharm ψharm L0 slope C0 nested
  exact integral_test_mul_of_cutoff_flux_square Fc Kc.measurable
    (χs.continuous.comp Pc).measurable (fun x => χ0 (P x)) (fun x => one (P x))
    χK B0 (H.trans bulk)

#print axioms smooth_rellich_projected_flux_L2_bound
#print axioms smooth_rellich_test_bound_of_bulk
end
end WassersteinHarmonicMapUniqueness
