import MathProofs.SequentialCurvatureCheapRowsW51
import MathProofs.SequentialNarrowObsCacheN5W40Certified

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem curvature_obs_mass_four_five_w51 : curvatureObsMassW51 4 5 ≤ 2/5 := by
  refine (curvature_obs_mass_of_cache_w51 NarrowObsCacheN5W40.table NarrowObsCacheN5W40.all_cached).trans ?_
  have h : (∑ q : QNode 5, (curvatureObsBoxW51 (NarrowObsCacheN5W40.table q)).hi) = (135707483373849527580553853329911060740:ℤ) := by
    decide +kernel
  unfold DyadicBox.upper
  rw [← Finset.sum_div, ← Int.cast_sum, h]
  norm_num [DyadicBox.scale]

#print axioms curvature_obs_mass_four_five_w51
end MathProofs.SequentialRobustLearning
