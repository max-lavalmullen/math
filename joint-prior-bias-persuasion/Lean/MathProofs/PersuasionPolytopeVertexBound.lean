import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! A finite list of halfspaces admits at most one extreme point for each
set of tight inequalities. This gives a fixed bound on all vertex-label
queries of a template, regardless of the fitted rational coefficients. -/
namespace JointPriorBiasPersuasion
open Set
noncomputable section

variable {E J : Type*} [AddCommGroup E] [Module ℝ E] [Fintype J]

def finiteHalfspacePolytope (g : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) : Set E :=
  {x | ∀ j, g j x ≤ b j}

private theorem finite_positive_minimum (f : J → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ e > (0:ℝ), ∀ j, e ≤ f j := by
  classical
  suffices H : ∀ S : Finset J, ∃ e > (0:ℝ), ∀ j ∈ S, e ≤ f j by
    obtain ⟨e,he,h⟩ := H Finset.univ
    exact ⟨e,he,fun j ↦ h j (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert j S hnot ih =>
    obtain ⟨e,he,h⟩ := ih
    refine ⟨min e (f j),lt_min he (hf j),fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h k hk)

theorem extreme_point_active_rows_separate (g : J → E →ₗ[ℝ] ℝ) (b : J → ℝ)
    {x : E} (hx : x ∈ (finiteHalfspacePolytope g b).extremePoints ℝ)
    (v : E) (hv : ∀ j, g j x=b j → g j v=0) : v=0 := by
  classical
  obtain ⟨hfeas,hext⟩ := mem_extremePoints_iff_left.mp hx
  let allowance (j : J) := if g j x=b j then 1 else (b j-g j x)/(1+|g j v|)
  have hp (j : J) : 0 < allowance j := by
    dsimp [allowance]
    split
    · norm_num
    · rename_i h
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hfeas j) h)) (by positivity)
  obtain ⟨e,he,hallow⟩ := finite_positive_minimum allowance hp
  have hroom (j : J) : |e*g j v| ≤ b j-g j x := by
    by_cases h : g j x=b j
    · rw [hv j h,h,mul_zero,abs_zero,sub_self]
    · have hd : 0 < 1+|g j v| := by positivity
      have hb : e ≤ (b j-g j x)/(1+|g j v|) := by simpa [allowance,h] using hallow j
      rw [abs_mul,abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left (by linarith : |g j v| ≤ 1+|g j v|) he.le).trans
        ((le_div_iff₀ hd).mp hb)
  have hplus : x+e • v ∈ finiteHalfspacePolytope g b := by
    intro j
    change g j (x+e • v) ≤ b j
    rw [map_add,map_smul,smul_eq_mul]
    linarith [(abs_le.mp (hroom j)).2]
  have hminus : x-e • v ∈ finiteHalfspacePolytope g b := by
    intro j
    change g j (x-e • v) ≤ b j
    rw [map_sub,map_smul,smul_eq_mul]
    linarith [(abs_le.mp (hroom j)).1]
  have hseg : x ∈ openSegment ℝ (x+e • v) (x-e • v) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    module
  have heq := hext _ hplus _ hminus hseg
  have hz : e • v=0 := add_left_cancel
    (show x+e • v=x+0 from heq.trans (add_zero x).symm)
  exact (smul_eq_zero.mp hz).resolve_left he.ne'

def activeHalfspaceRows (g : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) (x : E) : Finset J := by
  classical
  exact Finset.univ.filter (fun j ↦ g j x=b j)

@[simp] theorem mem_activeHalfspaceRows (g : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) (x : E) (j : J) :
    j ∈ activeHalfspaceRows g b x ↔ g j x=b j := by
  classical
  simp [activeHalfspaceRows]

theorem active_rows_injective_on_extreme_points (g : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) :
    Set.InjOn (activeHalfspaceRows g b) ((finiteHalfspacePolytope g b).extremePoints ℝ) := by
  intro x hx y hy hrows
  have hzero : y-x=0 := extreme_point_active_rows_separate g b hx (y-x) (by
    intro j hj
    have hm : j ∈ activeHalfspaceRows g b x := (mem_activeHalfspaceRows _ _ _ _).2 hj
    rw [hrows] at hm
    rw [map_sub,(mem_activeHalfspaceRows _ _ _ _).1 hm,hj,sub_self])
  exact (sub_eq_zero.mp hzero).symm

def extremePointActiveEmbedding (g : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) :
    ((finiteHalfspacePolytope g b).extremePoints ℝ) ↪ Finset J where
  toFun x := activeHalfspaceRows g b x.val
  inj' := fun x y h ↦ Subtype.ext (active_rows_injective_on_extreme_points g b x.prop y.prop h)

theorem finiteHalfspacePolytope_vertex_count (g : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) :
    Finite ((finiteHalfspacePolytope g b).extremePoints ℝ) ∧
    Nat.card ((finiteHalfspacePolytope g b).extremePoints ℝ) ≤ 2^Fintype.card J := by
  classical
  let e := extremePointActiveEmbedding g b
  letI := Fintype.ofInjective e e.injective
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card,← Fintype.card_finset]
  exact Fintype.card_le_of_injective e e.injective

theorem finiteHalfspacePolytope_convex (g : J → E →ₗ[ℝ] ℝ) (b : J → ℝ) :
    Convex ℝ (finiteHalfspacePolytope g b) := by
  intro x hx y hy a c ha hc hac j
  change g j (a • x+c • y) ≤ b j
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ a*b j+c*b j :=
      add_le_add (mul_le_mul_of_nonneg_left (hx j) ha) (mul_le_mul_of_nonneg_left (hy j) hc)
    _ = b j := by rw [← add_mul,hac,one_mul]

section Compact
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem halfspacePolytope_convexHull_vertices (g : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (hc : IsCompact (finiteHalfspacePolytope g b)) :
    convexHull ℝ ((finiteHalfspacePolytope g b).extremePoints ℝ)=finiteHalfspacePolytope g b := by
  letI := (finiteHalfspacePolytope_vertex_count g b).1
  have hi : ((finiteHalfspacePolytope g b).extremePoints ℝ).Finite := Set.toFinite _
  have h := closure_convexHull_extremePoints hc (finiteHalfspacePolytope_convex g b)
  rwa [hi.isClosed_convexHull.closure_eq] at h

/-- Checking every vertex proves the inference even if the fitted inequalities
and assigned facets used by a candidate template were incorrect. -/
theorem all_vertex_labels_certify_convex_inclusion (g : J → V →ₗ[ℝ] ℝ) (b : J → ℝ)
    (hc : IsCompact (finiteHalfspacePolytope g b)) {C : Set V} (hC : Convex ℝ C)
    (hv : (finiteHalfspacePolytope g b).extremePoints ℝ ⊆ C) :
    finiteHalfspacePolytope g b ⊆ C := by
  rw [← halfspacePolytope_convexHull_vertices g b hc]
  exact convexHull_min hv hC

end Compact

#print axioms extreme_point_active_rows_separate
#print axioms active_rows_injective_on_extreme_points
#print axioms finiteHalfspacePolytope_vertex_count
#print axioms all_vertex_labels_certify_convex_inclusion

end
end JointPriorBiasPersuasion
