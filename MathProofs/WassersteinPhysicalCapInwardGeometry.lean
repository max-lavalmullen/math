import MathProofs.WassersteinFlatStripFromCap
import MathProofs.WassersteinActualFlatFluxIdentities

/-! Uniform flattening geometry, with constants depending only on the
slope of the chart. A physical epigraph ball yields all the positive
strip and frontier data needed by the inward-trace argument. -/
open Set Metric Filter InnerProductSpace
open scoped ContDiff Topology NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ

theorem split_dist_component_bounds (i : Fin (d+1)) (x y : P) :
    dist x.1 y.1 ≤ dist (rellichVerticalSplit i x) (rellichVerticalSplit i y) ∧
      |x.2-y.2| ≤ dist (rellichVerticalSplit i x) (rellichVerticalSplit i y) := by
  let A := rellichVerticalSplit i
  rw [dist_eq_norm (A x),← A.map_sub]
  have ed : ‖A (x-y)‖^2 = ‖x.1-y.1‖^2+(x.2-y.2)^2 := split_norm_sq i _ _
  constructor
  · rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [ed]
    linarith only [sq_nonneg (x.2-y.2)]
  · apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [ed,sq_abs]
    linarith only [sq_nonneg ‖x.1-y.1‖]

theorem graphChart_physical_displacement (i : Fin (d+1)) {g : X → ℝ} {L : ℝ≥0}
    (gL : LipschitzWith L g) (x₀ : X) (z : E) :
    dist (euclideanGraphChart i g gL.continuous z) (rellichGraphPoint i g x₀) ≤
      ((L:ℝ)+2)*dist z (rellichVerticalSplit i (x₀,0)) := by
  let A := rellichVerticalSplit i
  let w := A.symm z
  let c := A (x₀,0)
  have zw : A w = z := A.apply_symm_apply _
  have B := split_dist_component_bounds i w (x₀,0)
  change dist w.1 x₀ ≤ dist (A w) c ∧ |w.2-0| ≤ dist (A w) c at B
  rw [zw,sub_zero] at B
  have hs : |g w.1-g x₀| ≤ (L:ℝ)*dist w.1 x₀ := by
    simpa only [Real.dist_eq] using gL.dist_le_mul w.1 x₀
  have ht : |w.2+g w.1-g x₀| ≤ |w.2|+|g w.1-g x₀| := by
    rw [add_sub_assoc]
    exact abs_add_le _ _
  have eq : euclideanGraphChart i g gL.continuous z = A (w.1,w.2+g w.1) := by
    rw [← zw]
    exact euclideanGraphChart_at_split i gL.continuous w
  rw [eq]
  change dist (A (w.1,w.2+g w.1)) (A (x₀,g x₀)) ≤ (↑L+2)*dist z c
  rw [dist_eq_norm (A (w.1,w.2+g w.1)),← A.map_sub]
  have h := split_norm_le_sum i (w.1-x₀) (w.2+g w.1-g x₀)
  change ‖A ((w.1,w.2+g w.1)-(x₀,g x₀))‖ ≤ _
  refine h.trans ?_
  rw [← dist_eq_norm]
  have hL := mul_le_mul_of_nonneg_left B.1 L.coe_nonneg
  linarith only [B.1,B.2,hs,ht,hL]

theorem physical_epigraph_ball_gives_inward_geometry
    (i : Fin (d+1)) {g : X → ℝ} {L : ℝ≥0} (gL : LipschitzWith L g)
    (x₀ : X) {r : ℝ} (r0 : 0 < r) {Ω Q : Set E} (oΩ : IsOpen Ω)
    (shape : ∀ z ∈ ball (rellichGraphPoint i g x₀) (3*((L:ℝ)+2)*r),
      z ∈ Ω ↔ z ∈ rellichSmoothEpigraph i g)
    (separate : Disjoint (ball (rellichGraphPoint i g x₀) (3*((L:ℝ)+2)*r)) Q) :
    let C := euclideanGraphChart i g gL.continuous
    let c := rellichVerticalSplit i (x₀,0)
    (∀ z ∈ ball c (3*r), z ∈ C ⁻¹' Ω ↔ z ∈ flatPositiveSide i) ∧
    C ⁻¹' Ω ∩ ball c (3*r) ⊆ C ⁻¹' (Ω \ Q) ∧
    closedBall x₀ (r/4) ×ˢ Ioo (0:ℝ) (r/4) ⊆
      (rellichVerticalSplit i) ⁻¹' (C ⁻¹' Ω ∩ ball c (r/2)) ∧
    (∀ x ∈ closedBall x₀ (r/4), rellichVerticalSplit i (x,g x) ∈ frontier Ω) := by
  dsimp only
  let C := euclideanGraphChart i g gL.continuous
  let A := rellichVerticalSplit i
  let c := A (x₀,0)
  let y := rellichGraphPoint i g x₀
  have lc : 0 < (L:ℝ)+2 := by positivity
  have cap (z : E) (hz : z ∈ ball c (3*r)) : C z ∈ ball y (3*((L:ℝ)+2)*r) := by
    have t := (graphChart_physical_displacement i gL x₀ z).trans_lt
      (mul_lt_mul_of_pos_left (show dist z c < 3*r from hz) lc)
    change dist (C z) y < 3*((L:ℝ)+2)*r
    rw [show 3*((L:ℝ)+2)*r = ((L:ℝ)+2)*(3*r) by ring]
    exact t
  have geom : ∀ z ∈ ball c (3*r), z ∈ C ⁻¹' Ω ↔ z ∈ flatPositiveSide i := by
    intro z hz
    change C z ∈ Ω ↔ _
    rw [shape _ (cap _ hz)]
    have eq : C z = A ((A.symm z).1,(A.symm z).2+g (A.symm z).1) := by
      exact (congrArg C (A.apply_symm_apply z).symm).trans
        (euclideanGraphChart_at_split i gL.continuous (A.symm z))
    rw [eq]
    change g ((A.symm (A ((A.symm z).1, (A.symm z).2+g (A.symm z).1))).1) <
      ((A.symm (A ((A.symm z).1, (A.symm z).2+g (A.symm z).1))).2) ↔
      0 < (A.symm z).2
    rw [A.symm_apply_apply]
    simp only
    constructor <;> intro h <;> linarith only [h]
  have strip := flat_positive_strip_from_center_ball i x₀ r0 geom
  refine ⟨geom,?_,strip,?_⟩
  · intro z hz
    exact ⟨hz.1,fun h => disjoint_left.mp separate (cap _ hz.2) h⟩
  · intro x hx
    have hb : A (x,(0:ℝ)) ∈ ball c (3*r) := by
      rw [mem_ball,dist_eq_norm,← A.map_sub,show ((x,0):P)-(x₀,0) = (x-x₀,0) from Prod.ext rfl (sub_zero _)]
      have h := (split_norm_le_sum i (x-x₀) 0)
      rw [abs_zero,add_zero,← dist_eq_norm] at h
      exact h.trans_lt ((show dist x x₀ ≤ r/4 from hx).trans_lt (by linarith))
    have out : flatChart i g gL.continuous (x,0) ∉ Ω := by
      rw [← euclideanGraphChart_at_split i gL.continuous (x,0)]
      have t := (geom _ hb).mp
      intro h
      have j := t h
      change 0 < (A.symm (A (x,0))).2 at j
      simpa only [A.symm_apply_apply,lt_self_iff_false] using j
    have F := graph_point_frontier_of_inward_strip i gL.continuous oΩ (show 0 < r/4 by positivity)
      (fun t ht => by
        rw [← euclideanGraphChart_at_split i gL.continuous (x,t)]
        exact (strip (show (x,t) ∈ closedBall x₀ (r/4) ×ˢ Ioo (0:ℝ) (r/4) from ⟨hx,ht⟩)).1)
      out
    change A (x,0+g x) ∈ frontier Ω at F
    simpa only [zero_add] using F

#print axioms graphChart_physical_displacement
#print axioms physical_epigraph_ball_gives_inward_geometry
end
end WassersteinHarmonicMapUniqueness
