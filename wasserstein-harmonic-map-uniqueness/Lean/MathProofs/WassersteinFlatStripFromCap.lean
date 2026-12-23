import MathProofs.WassersteinFlatDQSupport
import MathProofs.WassersteinFlattenedWeakCore
import MathProofs.WassersteinEuclideanGraphChart

/-! Concrete compact substrips of a flattened chart, and horizontal
support control from a physical cap. -/
open Set Filter Metric MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "P" => X × ℝ
local notation "E" => SourceEuclidean (d+1)

theorem split_norm_sq (i : Fin (d+1)) (x : X) (t : ℝ) :
    ‖rellichVerticalSplit i (x,t)‖^2 = ‖x‖^2+t^2 := by
  rw [← real_inner_self_eq_norm_sq,rellichVerticalSplit_inner i,real_inner_self_eq_norm_sq,pow_two]
  simp [pow_two]

theorem split_norm_le_sum (i : Fin (d+1)) (x : X) (t : ℝ) :
    ‖rellichVerticalSplit i (x,t)‖ ≤ ‖x‖+|t| := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))).mp
  rw [split_norm_sq]
  nlinarith only [sq_abs t, mul_nonneg (norm_nonneg x) (abs_nonneg t)]

theorem horizontal_split_contraction (i : Fin (d+1)) (x y : E) :
    dist (graphHorizontal i x) (graphHorizontal i y) ≤ dist x y := by
  let A := rellichVerticalSplit i
  let z := A.symm (x-y)
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  change ‖z.1‖ ≤ ‖x-y‖
  rw [show x-y = A z from (A.apply_symm_apply _).symm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [show z = (z.1,z.2) from rfl,split_norm_sq]
  linarith only [sq_nonneg z.2]

theorem flat_positive_strip_from_center_ball (i : Fin (d+1)) (x₀ : X)
    {r : ℝ} (r0 : 0 < r) {G : Set E}
    (geom : ∀ z ∈ ball (rellichVerticalSplit i (x₀,0)) (3*r),
      z ∈ G ↔ z ∈ flatPositiveSide i) :
    closedBall x₀ (r/4) ×ˢ Ioo (0:ℝ) (r/4) ⊆
      (rellichVerticalSplit i) ⁻¹' (G ∩ ball (rellichVerticalSplit i (x₀,0)) (r/2)) := by
  let A := rellichVerticalSplit i
  intro z hz
  have ed : dist (A z) (A (x₀,0)) ≤ dist z.1 x₀+|z.2| := by
    rw [dist_eq_norm,dist_eq_norm,← A.map_sub]
    have e : z-((x₀,0):P) = (z.1-x₀,z.2) := Prod.ext rfl (sub_zero _)
    rw [e]
    exact split_norm_le_sum i (z.1-x₀) z.2
  have dx : dist z.1 x₀ ≤ r/4 := hz.1
  have ht : 0 < z.2 ∧ z.2 < r/4 := hz.2
  rw [abs_of_pos ht.1] at ed
  have h2 : A z ∈ ball (A (x₀,0)) (r/2) := lt_of_le_of_lt ed (by linarith [ht.2])
  have h3 : A z ∈ ball (A (x₀,0)) (3*r) := ball_subset_ball (by linarith) h2
  have hs : A z ∈ flatPositiveSide i := by
    change 0 < (A.symm (A z)).2
    rw [A.symm_apply_apply]
    exact ht.1
  exact ⟨(geom _ h3).mpr hs,h2⟩

theorem graph_point_frontier_of_inward_strip (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g)
    {Ω : Set E} (oΩ : IsOpen Ω) {x : X} {T : ℝ} (T0 : 0 < T)
    (hin : ∀ t ∈ Ioo (0:ℝ) T, flatChart i g gc (x,t) ∈ Ω)
    (hout : flatChart i g gc (x,0) ∉ Ω) :
    flatChart i g gc (x,0) ∈ frontier Ω := by
  rw [frontier,oΩ.interior_eq]
  refine ⟨?_,hout⟩
  have c : Continuous (fun t : ℝ => flatChart i g gc (x,t)) :=
    (flatChart i g gc).continuous.comp (continuous_const.prodMk continuous_id)
  have d : Tendsto (fun t : ℝ => flatChart i g gc (x,t)) (𝓝[>] (0:ℝ)) (𝓝 (flatChart i g gc (x,0))) :=
    (c.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto d ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 T from
    Ioo_mem_nhdsGT T0).mono hin)

theorem graph_cutoff_support_projects_into_cap (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g)
    {f : E → ℝ} {y : E} {r : ℝ} (supp : tsupport f ⊆ closedBall y r) :
    ∀ x ∉ closedBall (graphHorizontal i y) r, ∀ t : ℝ, flatChart i g gc (x,t) ∉ tsupport f := by
  intro x hx t ht
  have m : dist (flatChart i g gc (x,t)) y ≤ r := supp ht
  have h := (horizontal_split_contraction i (flatChart i g gc (x,t)) y).trans m
  have eq : graphHorizontal i (flatChart i g gc (x,t)) = x := by
    change ((rellichVerticalSplit i).symm (rellichVerticalSplit i (x,t+g x))).1 = x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [eq] at h
  exact hx h

#print axioms flat_positive_strip_from_center_ball
#print axioms graph_point_frontier_of_inward_strip
#print axioms graph_cutoff_support_projects_into_cap
end
end WassersteinHarmonicMapUniqueness
