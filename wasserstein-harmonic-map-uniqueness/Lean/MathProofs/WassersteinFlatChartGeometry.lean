import MathProofs.WassersteinEuclideanGraphChart

/-! Tangential translation preserves the exact flat side and the rank-one
shear is independent of the vertical variable. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)
local notation "P" => X × ℝ

theorem euclideanGraphChart_horizontal (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g)
    (x : E) : graphHorizontal i (euclideanGraphChart i g gc x) = graphHorizontal i x := by
  let A := rellichVerticalSplit i
  change (A.symm (A ((A.symm x).1,(A.symm x).2+g ((A.symm x).1)))).1 = (A.symm x).1
  rw [A.symm_apply_apply]

theorem positive_flat_height_translate_tangent (i : Fin (d+1)) (x : E) (z : X) :
    0 < ((rellichVerticalSplit i).symm (x+rellichVerticalSplit i (z,0))).2 ↔
      0 < ((rellichVerticalSplit i).symm x).2 := by
  rw [map_add,ContinuousLinearEquiv.symm_apply_apply,Prod.snd_add,add_zero]

theorem chart_flat_epigraph (i : Fin (d+1)) {g : X → ℝ} (gc : Continuous g) (x : E) :
    g (graphHorizontal i x) < ((rellichVerticalSplit i).symm (euclideanGraphChart i g gc x)).2 ↔
      0 < ((rellichVerticalSplit i).symm x).2 := by
  let A := rellichVerticalSplit i
  change g ((A.symm x).1) < (A.symm (A ((A.symm x).1,(A.symm x).2+g ((A.symm x).1)))).2 ↔
    0 < (A.symm x).2
  rw [A.symm_apply_apply]
  exact lt_add_iff_pos_left _

theorem euclideanGraphChart_inverse_derivative_at_image (i : Fin (d+1))
    {g : X → ℝ} (gs : ContDiff ℝ ∞ g) (x : E) :
    fderiv ℝ ((euclideanGraphChart i g gs.continuous).symm : E → E)
        (euclideanGraphChart i g gs.continuous x) =
      ContinuousLinearMap.id ℝ E - euclideanGraphRankOne i g x := by
  rw [(euclideanGraphChart_derivatives i gs _).2]
  unfold euclideanGraphRankOne
  rw [euclideanGraphChart_horizontal]

#print axioms positive_flat_height_translate_tangent
#print axioms euclideanGraphChart_inverse_derivative_at_image
end
end WassersteinHarmonicMapUniqueness
