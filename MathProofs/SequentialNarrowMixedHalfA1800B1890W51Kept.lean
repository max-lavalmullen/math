import MathProofs.SequentialNarrowMixedHalfA1800B1890W51
import MathProofs.SequentialNarrowCurvatureA1800B1890W47Panel03BatchW49
import MathProofs.SequentialNarrowCurvatureA1800B1890W47Panel04BatchW49
import MathProofs.SequentialNarrowCurvatureA1800B1890W47Panel05BatchW49
import MathProofs.SequentialNarrowCurvatureA1800B1890W47Panel06BatchW49
import MathProofs.SequentialNarrowCurvatureA1800B1890W47Panel07BatchW49
import MathProofs.SequentialNarrowCurvatureA1800B1890W47Panel08BatchW49

open Set
namespace MathProofs.SequentialRobustLearning.NarrowMixedHalfA1800B1890W51
open DyadicBox
open MathProofs.SequentialRobustLearning.NarrowScalarA1800B1890W47
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem all_kept_rows (p : NarrowCurvTimeW47) (h : E ≤ p.1.val) : KeptRow p := by
  rcases p with ⟨j,k,t⟩
  fin_cases j
  · norm_num [E] at h
  · norm_num [E] at h
  · norm_num [E] at h
  · exact NarrowCurvAssemblyA1800B1890W47.Panel03.checked k t
  · exact NarrowCurvAssemblyA1800B1890W47.Panel04.checked k t
  · exact NarrowCurvAssemblyA1800B1890W47.Panel05.checked k t
  · exact NarrowCurvAssemblyA1800B1890W47.Panel06.checked k t
  · exact NarrowCurvAssemblyA1800B1890W47.Panel07.checked k t
  · exact NarrowCurvAssemblyA1800B1890W47.Panel08.checked k t
#print axioms all_kept_rows
end MathProofs.SequentialRobustLearning.NarrowMixedHalfA1800B1890W51
