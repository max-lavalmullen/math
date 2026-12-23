import MathProofs.WassersteinRationalSurfaceCaps

/-! One radius and one first-slope bound work in local epigraph charts
centered at every boundary point of a bounded Lipschitz domain. -/
open Set Metric
open scoped NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "J" => (Fin d → ℝ)

theorem uniform_rigid_epigraph_balls {Ω : Set E} (oΩ : IsOpen Ω)
    (bΩ : Bornology.IsBounded Ω) (ch : HasRigidLipschitzBoundaryCharts Ω) :
    ∃ (K : ℝ≥0) (R : ℝ), 1 ≤ K ∧ 0 < R ∧
      ∀ y ∈ frontier Ω, ∃ (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
        (g : J → ℝ), LipschitzWith K g ∧
        Ω ∩ ball y R = sobRigidEpigraph i T a g ∩ ball y R := by
  classical
  have cmp : IsCompact (frontier Ω) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (bΩ.closure.subset frontier_subset_closure)
  have hh (y : frontier Ω) : ∃ (W : Set E) (i : Fin (d+1)) (T : E ≃ₗᵢ[ℝ] E) (a : E)
      (g : J → ℝ) (K : ℝ≥0) (s : ℝ), 0 < s ∧ ball (y:E) (2*s) ⊆ W ∧
      LipschitzWith K g ∧ Ω ∩ W = sobRigidEpigraph i T a g ∩ W := by
    have hy : (y:E) ∈ closure Ω \ interior Ω := y.property
    rw [oΩ.interior_eq] at hy
    obtain ⟨W,i,T,a,g,K,yW,oW,lip,h⟩ := ch y hy.1 hy.2
    obtain ⟨r,r0,hr⟩ := Metric.isOpen_iff.mp oW y yW
    refine ⟨W,i,T,a,g,K,r/2,by positivity,?_ ,lip,h⟩
    rwa [show 2*(r/2) = r by ring]
  choose W i T a g K s s0 e lip eq using hh
  let V (y : frontier Ω) := ball (y:E) (s y)
  have cover : frontier Ω ⊆ ⋃ y : frontier Ω, V y := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (s0 ⟨y,hy⟩)⟩
  obtain ⟨F,hF⟩ := cmp.elim_finite_subcover V (fun _ => isOpen_ball) cover
  obtain ⟨R,R0,Rs⟩ := finite_positive_lower_surface F s (fun j _ => s0 j)
  let L := max 1 (F.sup K)
  refine ⟨L,R,le_max_left _ _,R0,?_⟩
  intro y hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hF hy)
  obtain ⟨jF,jy⟩ := mem_iUnion.mp hj
  have jL : K j ≤ L := (Finset.le_sup (f:=K) jF).trans (le_max_right _ _)
  have inc : ball y R ⊆ W j := by
    intro x hx
    apply e j
    have jdist : dist y (j:E) < s j := jy
    have xdist : dist x y < R := hx
    exact (dist_triangle x y j).trans_lt (by linarith [Rs j jF])
  refine ⟨i j,T j,a j,g j,(lip j).weaken jL,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hb⟩
    exact ⟨(show x ∈ sobRigidEpigraph (i j) (T j) (a j) (g j) ∩ W j from
      eq j ▸ ⟨hx,inc hb⟩).1,hb⟩
  · rintro ⟨hx,hb⟩
    exact ⟨(show x ∈ Ω ∩ W j from (eq j).symm ▸ ⟨hx,inc hb⟩).1,hb⟩

#print axioms uniform_rigid_epigraph_balls
end
end WassersteinHarmonicMapUniqueness
