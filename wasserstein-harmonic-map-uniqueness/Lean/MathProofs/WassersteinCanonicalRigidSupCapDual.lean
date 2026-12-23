import MathProofs.WassersteinCanonicalSupCapDual
import MathProofs.WassersteinRigidCanonicalCovariance
import MathProofs.WassersteinRigidChartCovariance
import MathProofs.WassersteinRigidGraphProjectedSurface

/-! Rotate and translate the local smooth-graph physical-cap estimate
back to the original domain. The two canonical kernels are connected
by their genuine Dirichlet pairings, not an assumed covariance. -/
open Set Metric Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff NNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "ℒX" => (volume : Measure X)

set_option maxHeartbeats 4300000 in
theorem canonical_rigid_smooth_cap_dual_from_Green_sup
    {Ω : Set E} (oΩ : IsOpen Ω) (bΩ : Bornology.IsBounded Ω) (ne : Ωᶜ.Nonempty)
    (ch : HasRigidLipschitzBoundaryCharts Ω) {R : ℝ} (R0 : 0 ≤ R) (sub : Ω ⊆ closedBall 0 R)
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (hd : 2 ≤ d+1) (p : Ω) {s : ℝ} (s0 : 0 < s) (inside : closedBall (p:E) s ⊆ Ω)
    (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
    {g : X → ℝ} (gs : ContDiff ℝ ∞ g)
    {L M : ℝ≥0} (gl : LipschitzWith L g) (lip : LipschitzWith M (fderiv ℝ g))
    (x₀ : X) {r : ℝ} (r0 : 0 < r)
    (shape : ∀ z ∈ ball (rigidRellichGraph i T a g x₀) (3*((L:ℝ)+2)*r),
      z ∈ Ω ↔ z ∈ (sobRigidHomeomorph T a) '' rellichSmoothEpigraph i g)
    (separate : Disjoint (ball (rigidRellichGraph i T a g x₀) (3*((L:ℝ)+2)*r)) (closedBall (p:E) s))
    {t : ℝ} (t0 : 0 < t) (ht : 16*t ≤ r)
    {B : ℝ} (B0 : 0 ≤ B)
    (supG : ∀ x ∈ Ω ∩ closedBall (rigidRellichGraph i T a g x₀) (4*t),
      ‖canonicalGreenCandidate oΩ η p x‖ ≤ B) :
    ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ closedBall (rigidRellichGraph i T a g x₀) t →
      (∫ z, f z ∂ambientHarmonicFiber η p) ≤ (fundamentalFluxConstant (d+1))⁻¹ *
        (Real.sqrt (canonicalSmoothCapBulkConstant (d+1) (L:ℝ)*(B^2*((t⁻¹)^3*t^(d+1)))) *
          Real.sqrt (∫ x in closedBall x₀ (r/4), (f (rigidRellichGraph i T a g x))^2 ∂ℒX)) := by
  let H := sobRigidHomeomorph T a
  let G := H ⁻¹' Ω
  let y₀ := rellichGraphPoint i g x₀
  let y := H y₀
  have Hdist (x w : E) : dist (H x) (H w) = dist x w := (sobRigidHomeomorph_isometry T a).dist_eq _ _
  have Hs : ContDiff ℝ ∞ H := T.toContinuousLinearEquiv.contDiff.add contDiff_const
  have oG : IsOpen G := oΩ.preimage H.continuous
  have h0 (x : E) (hx : x ∈ G) : dist x 0 ≤ R+‖a‖ := by
    rw [← Hdist]
    have hx' : H x ∈ closedBall 0 R := sub hx
    have a0 : H (0:E) = a := by change T 0+a = a; rw [map_zero,zero_add]
    rw [a0]
    exact (dist_triangle (H x) 0 a).trans (by
      rw [dist_zero_left]
      exact add_le_add_right (show dist (H x) 0 ≤ R from hx') _)
  have subG : G ⊆ closedBall 0 (R+‖a‖) := h0
  have bG : Bornology.IsBounded G := (isBounded_closedBall : Bornology.IsBounded (closedBall (0:E) (R+‖a‖))).subset subG
  have RG : 0 ≤ R+‖a‖ := add_nonneg R0 (norm_nonneg _)
  have cG : HasRigidLipschitzBoundaryCharts G := rigid_boundary_charts_under_preimage T a ch
  have nG : G ≠ univ := by
    rcases ne with ⟨z,hz⟩
    intro eq
    have m : H (H.symm z) ∈ Ω := show H.symm z ∈ G from eq.symm ▸ mem_univ _
    exact hz (H.apply_symm_apply z ▸ m)
  obtain ⟨κ,kP,repκ⟩ := canonical_weak_lift_kernel_exists oG RG subG
  letI : IsMarkovKernel κ := kP
  let q : G := ⟨H.symm p,by change H (H.symm p) ∈ Ω; rw [H.apply_symm_apply]; exact p.property⟩
  have pq : H q = p := H.apply_symm_apply _
  have inG : closedBall (q:E) s ⊆ G := by
    intro x hx
    apply inside
    rw [mem_closedBall,← pq,Hdist]
    exact hx
  have shapeG (z : E) (hz : z ∈ ball y₀ (3*((L:ℝ)+2)*r)) :
      z ∈ G ↔ z ∈ rellichSmoothEpigraph i g := by
    change H z ∈ Ω ↔ _
    have hball : H z ∈ ball y (3*((L:ℝ)+2)*r) := by rw [mem_ball,Hdist]; exact hz
    rw [shape _ hball]
    exact H.injective.mem_set_image
  have sepG : Disjoint (ball y₀ (3*((L:ℝ)+2)*r)) (closedBall (q:E) s) := by
    refine disjoint_left.mpr fun z zb zc => ?_
    have h1 : H z ∈ ball y (3*((L:ℝ)+2)*r) := by
      change dist (H z) y < _
      rw [Hdist]
      exact zb
    have h2 : H z ∈ closedBall (p:E) s := by
      rw [mem_closedBall,← pq,Hdist]
      exact zc
    exact disjoint_left.mp separate h1 h2
  have sup' (z : E) (hz : z ∈ G ∩ closedBall y₀ (4*t)) :
      ‖canonicalGreenCandidate oG κ q z‖ ≤ B := by
    have cov := canonical_green_rigid_covariance T a rfl oG bG cG nG oΩ bΩ ch RG R0 subG sub
      κ repκ η repη q z hz.1
    have eq : (⟨H q,q.property⟩ : Ω) = p := Subtype.ext pq
    change canonicalGreenCandidate oG κ q z =
      canonicalGreenCandidate oΩ η ⟨H q,q.property⟩ (H z) at cov
    rw [eq] at cov
    rw [cov]
    apply supG _ ⟨hz.1,?_⟩
    change dist (H z) (H y₀) ≤ 4*t
    rw [Hdist]
    exact hz.2
  intro f fs fc hf
  let h := f ∘ H
  have hs : ContDiff ℝ ∞ h := fs.comp Hs
  have hc : HasCompactSupport h := fc.comp_homeomorph H
  have ht' : tsupport h ⊆ closedBall y₀ t := by
    rw [show tsupport h = H ⁻¹' tsupport f from by
      rw [tsupport,tsupport,H.preimage_closure]; rfl]
    intro z hz
    have q : dist (H z) (H y₀) ≤ t := hf hz
    rwa [Hdist] at q
  have ineq := canonical_smooth_physical_cap_dual_from_Green_sup oG bG cG RG subG κ repκ hd q s0 inG
    i gs gl lip x₀ r0 shapeG sepG t0 ht B0 sup' h hs hc ht'
  have eq : (⟨H q,q.property⟩ : Ω) = p := Subtype.ext pq
  have pair := canonical_harmonic_pairing_rigid_covariance T a rfl oG bG cG nG oΩ bΩ ch RG R0
    subG sub κ repκ η repη q fs.continuous
  change (∫ z, h z ∂ambientHarmonicFiber κ q) = ∫ z, f z ∂ambientHarmonicFiber η ⟨H q,q.property⟩ at pair
  rw [eq] at pair
  have eqMap : (∫ z, h z ∂ambientHarmonicFiber κ q) = ∫ z : frontier G, h z ∂κ q :=
    integral_map measurable_subtype_coe.aemeasurable hs.continuous.aestronglyMeasurable
  exact (le_of_eq (pair.symm.trans eqMap)).trans ineq

#print axioms canonical_rigid_smooth_cap_dual_from_Green_sup
end
end WassersteinHarmonicMapUniqueness
