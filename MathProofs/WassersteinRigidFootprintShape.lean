import MathProofs.WassersteinMovingPhysicalCapGeometry
import MathProofs.WassersteinRigidChartCovariance

/-! Changing a graph away from the horizontal footprint of a physical
ball has no effect on the epigraph chart in that ball. -/
open Set Metric
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "J" => (Fin d → ℝ)

theorem rigid_epigraph_on_euclidean_footprint
    (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
    {g : J → ℝ} {h : X → ℝ} {x₀ : X} {y : E} {r : ℝ}
    (center : rigidRellichProjection i T a y = x₀)
    (eq : EqOn h (g ∘ (WithLp.ofLp : X → J)) (closedBall x₀ r)) :
    ∀ z ∈ closedBall y r,
      z ∈ sobRigidEpigraph i T a g ↔ z ∈ (sobRigidHomeomorph T a) '' rellichSmoothEpigraph i h := by
  let H := sobRigidHomeomorph T a
  let P := rigidRellichProjection i T a
  let A := rellichVerticalSplit i
  intro z hz
  have Hx : dist (P z) (P y) ≤ dist z y := by
    simpa only [NNReal.coe_one,one_mul] using (rigidRellichProjection_lipschitz i T a).dist_le_mul z y
  have B : P z ∈ closedBall x₀ r := by
    change dist (P z) x₀ ≤ r
    rw [← center]
    exact Hx.trans hz
  have G : z ∈ sobRigidEpigraph i T a g ↔ H.symm z ∈ rellichSmoothEpigraph i (g ∘ (WithLp.ofLp : X → J)) := by
    rw [← rigid_coordinate_graph_preimage_eq_rellich_epigraph T a i g]
    change z ∈ sobRigidEpigraph i T a g ↔ H (H.symm z) ∈ sobRigidEpigraph i T a g
    rw [H.apply_symm_apply]
  have img : z ∈ H '' rellichSmoothEpigraph i h ↔ H.symm z ∈ rellichSmoothEpigraph i h := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      rwa [H.symm_apply_apply]
    · intro hz
      exact ⟨H.symm z,hz,H.apply_symm_apply z⟩
  rw [G,img]
  change (g ∘ (WithLp.ofLp : X → J)) (P z) < (A.symm (H.symm z)).2 ↔
    h (P z) < (A.symm (H.symm z)).2
  rw [eq B]

theorem rigid_smooth_patch_from_coordinate_agreement
    (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
    {D U : Set E} {g : J → ℝ} {h : X → ℝ} {x₀ : X} {y : E} {r : ℝ}
    (center : rigidRellichProjection i T a y = x₀)
    (localD : D ∩ U = sobRigidEpigraph i T a g ∩ U)
    (sub : closedBall y r ⊆ U)
    (eq : EqOn h (g ∘ (WithLp.ofLp : X → J)) (closedBall x₀ r)) :
    ∀ z ∈ closedBall y r,
      z ∈ D ↔ z ∈ (sobRigidHomeomorph T a) '' rellichSmoothEpigraph i h := by
  intro z hz
  have I : z ∈ D ↔ z ∈ sobRigidEpigraph i T a g := by
    have hm : z ∈ D ∩ U ↔ z ∈ sobRigidEpigraph i T a g ∩ U := by rw [localD]
    constructor
    · exact fun hh => (hm.mp ⟨hh,sub hz⟩).1
    · exact fun hh => (hm.mpr ⟨hh,sub hz⟩).1
  exact I.trans (rigid_epigraph_on_euclidean_footprint i T a center eq z hz)

#print axioms rigid_smooth_patch_from_coordinate_agreement
end
end WassersteinHarmonicMapUniqueness
