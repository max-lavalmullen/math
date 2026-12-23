import MathProofs.PersuasionEssentialFacets
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A relative open patch in an affine plane spans the whole plane, so
the finite facet fitting procedure can choose independently positioned
crossings within that patch. -/
namespace JointPriorBiasPersuasion
open Set Metric
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem affineSpan_relative_ball (S : AffineSubspace ℝ V) {p : V} (hp : p∈S)
    {r : ℝ} (hr : 0 < r) :
    affineSpan ℝ (ball p r ∩ (S : Set V))=S := by
  apply le_antisymm
  · exact affineSpan_le.mpr (fun _ h ↦ h.2)
  · intro y hy
    let B := affineSpan ℝ (ball p r ∩ (S : Set V))
    have hpB : p∈B := mem_affineSpan ℝ ⟨mem_ball_self hr,hp⟩
    let t := r/(2*(‖y-p‖+1))
    have ht : 0 < t := div_pos hr (by positivity)
    let z := p+t • (y-p)
    have hzS : z∈S := by
      change p+t • (y-p)∈S
      rw [add_comm]
      exact S.smul_vsub_vadd_mem t hy hp hp
    have hz : z∈ball p r := by
      rw [mem_ball,dist_eq_norm]
      change ‖p+t • (y-p)-p‖<r
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
      dsimp [t]
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity : 0 < 2*(‖y-p‖+1))).2
        (by nlinarith [mul_nonneg hr.le (norm_nonneg (y-p))])
    have hzB : z∈B := mem_affineSpan ℝ ⟨hz,hzS⟩
    have hB := B.smul_vsub_vadd_mem t⁻¹ hzB hpB hpB
    change t⁻¹ • (z-p)+p∈B at hB
    have he : t⁻¹ • (z-p)+p=y := by
      dsimp [z]
      rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul,sub_add_cancel]
    rwa [he] at hB

theorem relative_ball_has_independent_spanning_crossings (S : AffineSubspace ℝ V)
    {p : V} (hp : p∈S) {r : ℝ} (hr : 0 < r) :
    ∃ t ⊆ ball p r ∩ (S : Set V), AffineIndependent ℝ ((↑) : t → V) ∧ affineSpan ℝ t=S := by
  obtain ⟨t,ht,hspan,hi⟩ := exists_affineIndependent ℝ V (ball p r ∩ (S : Set V))
  exact ⟨t,ht,hi,hspan.trans (affineSpan_relative_ball S hp hr)⟩

/-- The affine hyperplane is the fiber of the affine comparison, so patches
are relative to the actual chart rather than the larger ambient space
of unnormalized likelihood vectors. -/
def affineZeroPlane (a : V →ᵃ[ℝ] ℝ) : AffineSubspace ℝ V :=
  (affineSpan ℝ ({0}:Set ℝ)).comap a

@[simp] theorem mem_affineZeroPlane (a : V →ᵃ[ℝ] ℝ) (x : V) :
    x ∈ affineZeroPlane a ↔ a x=0 := by
  rw [affineZeroPlane,AffineSubspace.mem_comap,AffineSubspace.mem_affineSpan_singleton]

theorem affineZeroPlane_direction (a : V →ᵃ[ℝ] ℝ) {p : V} (hp : a p=0) :
    (affineZeroPlane a).direction=LinearMap.ker a.linear := by
  have hP : p∈affineZeroPlane a := (mem_affineZeroPlane a p).2 hp
  ext v
  rw [← (affineZeroPlane a).vadd_mem_iff_mem_direction v hP,LinearMap.mem_ker,mem_affineZeroPlane]
  have h := a.map_vadd' p v
  change a (v +ᵥ p)=a.linear v+a p at h
  rw [h,hp,add_zero]

theorem chart_hyperplane_patch_has_d_independent_points {d : ℕ}
    (a : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (ha : a.linear≠0)
    {p : Fin d → ℝ} (hp : a p=0) {r : ℝ} (hr : 0 < r) :
    ∃ z : Fin d → Fin d → ℝ, AffineIndependent ℝ z ∧
      affineSpan ℝ (Set.range z)=affineZeroPlane a ∧
      ∀ i, z i ∈ ball p r ∧ a (z i)=0 := by
  classical
  let S := affineZeroPlane a
  have hpS : p∈S := (mem_affineZeroPlane a p).2 hp
  obtain ⟨T,hT,hi,hspan⟩ := relative_ball_has_independent_spanning_crossings S hpS hr
  letI : Finite T := finite_of_fin_dim_affineIndependent ℝ hi
  letI : Fintype T := Fintype.ofFinite T
  have hne : T.Nonempty := (affineSpan_nonempty ℝ).1 ⟨p,by rwa [hspan]⟩
  letI : Nonempty T := hne.to_subtype
  have hRange : Set.range ((↑) : T → Fin d → ℝ)=T := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact z.prop
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  have hc := hi.finrank_vectorSpan_add_one
  rw [← direction_affineSpan,hRange,hspan,affineZeroPlane_direction a hp] at hc
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero ha
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  let e : Fin d ≃ T := (Fintype.equivFinOfCardEq (hc.symm.trans hd)).symm
  refine ⟨fun i ↦ (e i).val,hi.comp_embedding e.toEmbedding,?_,fun i ↦ ?_⟩
  · have he : Set.range (fun i ↦ (e i).val)=T := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        exact (e i).prop
      · intro hx
        exact ⟨e.symm ⟨x,hx⟩,by simp⟩
    rwa [he]
  · have hz := hT (e i).prop
    exact ⟨hz.1,(mem_affineZeroPlane a _).1 hz.2⟩

#print axioms affineSpan_relative_ball
#print axioms relative_ball_has_independent_spanning_crossings
#print axioms affineZeroPlane_direction
#print axioms chart_hyperplane_patch_has_d_independent_points

end
end JointPriorBiasPersuasion
