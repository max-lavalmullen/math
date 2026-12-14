import MathProofs.WassersteinBoundedLipschitzExtension
import MathProofs.WassersteinRellichSmoothEpigraph
import MathProofs.WassersteinRellichEuclideanSplit

/-! Rigid boundary charts persist after recentering and rotating the
whole domain. The Euclidean Rellich graph is precisely the transported
coordinate graph, with the sup-norm coordinates converted by ofLp. -/
open Set Metric Filter
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "X" => SourceEuclidean d
local notation "J" => (Fin d → ℝ)

theorem rigid_epigraph_under_rigid_preimage (T R : E ≃ₗᵢ[ℝ] E) (a c : E)
    (i : Fin (d+1)) (g : J → ℝ) :
    sobRigidHomeomorph T a ⁻¹' sobRigidEpigraph i R c g =
      sobRigidEpigraph i (R.trans T.symm) (T.symm (c-a)) g := by
  let H := sobRigidHomeomorph T a
  let A := sobRigidChart i R c
  let B := sobRigidChart i (R.trans T.symm) (T.symm (c-a))
  have e (z : J × ℝ) : H (B z) = A z := by
    let v := euclideanVerticalChart i z
    change T (T.symm (R v)+T.symm (c-a))+a = R v+c
    rw [map_add,T.apply_symm_apply,T.apply_symm_apply,add_assoc,sub_add_cancel]
  ext x
  change A.symm (H x) ∈ graphEpigraph g ↔ B.symm x ∈ graphEpigraph g
  have s : A.symm (H x) = B.symm x := by
    apply A.injective
    rw [A.apply_symm_apply,← e,B.apply_symm_apply]
  rw [s]

theorem rigid_boundary_charts_under_preimage (T : E ≃ₗᵢ[ℝ] E) (a : E)
    {Ω : Set E} (ch : HasRigidLipschitzBoundaryCharts Ω) :
    HasRigidLipschitzBoundaryCharts ((sobRigidHomeomorph T a) ⁻¹' Ω) := by
  let H := sobRigidHomeomorph T a
  intro x hx hnot
  have hx' : H x ∈ closure Ω := by
    change x ∈ H ⁻¹' closure Ω
    rwa [H.preimage_closure]
  obtain ⟨W,i,R,c,g,K,hw,ow,lip,eq⟩ := ch (H x) hx' hnot
  refine ⟨H ⁻¹' W,i,R.trans T.symm,T.symm (c-a),g,K,hw,ow.preimage H.continuous,lip,?_⟩
  rw [← preimage_inter,← rigid_epigraph_under_rigid_preimage,← preimage_inter,eq]

theorem rigid_coordinate_graph_preimage_eq_rellich_epigraph
    (T : E ≃ₗᵢ[ℝ] E) (a : E) (i : Fin (d+1)) (g : J → ℝ) :
    sobRigidHomeomorph T a ⁻¹' sobRigidEpigraph i T a g =
      rellichSmoothEpigraph i (g ∘ (WithLp.ofLp : X → J)) := by
  let H := sobRigidHomeomorph T a
  let A := sobRigidChart i T a
  let C := rellichVerticalSplit i
  have Eq (z : X × ℝ) : H (C z) = A (WithLp.ofLp z.1,z.2) := rfl
  ext x
  change A.symm (H x) ∈ graphEpigraph g ↔
    g (WithLp.ofLp (C.symm x).1) < (C.symm x).2
  have hxA : A.symm (H x) = (WithLp.ofLp (C.symm x).1,(C.symm x).2) := by
    apply A.injective
    rw [A.apply_symm_apply,← Eq,C.apply_symm_apply]
  rw [hxA]
  rfl

#print axioms rigid_boundary_charts_under_preimage
#print axioms rigid_coordinate_graph_preimage_eq_rellich_epigraph
end
end WassersteinHarmonicMapUniqueness
