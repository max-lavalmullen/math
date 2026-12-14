import MathProofs.SequentialMiddleMixedHalfA1890B1974W51
import MathProofs.SequentialMiddleCurvatureA1890B1974W48Panel06BatchW49
import MathProofs.SequentialMiddleCurvatureA1890B1974W48Panel07BatchW49
import MathProofs.SequentialMiddleCurvatureA1890B1974W48Panel08BatchW49
import MathProofs.SequentialMiddleCurvatureA1890B1974W48Panel09BatchW49
import MathProofs.SequentialMiddleCurvatureA1890B1974W48Panel10BatchW49

open Set
namespace MathProofs.SequentialRobustLearning.MiddleMixedHalfA1890B1974W51
open DyadicBox
open MathProofs.SequentialRobustLearning.MiddleScalarA1890B1974W48
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem all_kept_rows (p : MiddleCurvTimeW48) (h : E ≤ p.1.val) : KeptRow p := by
  rcases p with ⟨j,k,t⟩
  fin_cases j
  · norm_num [E] at h
  · norm_num [E] at h
  · norm_num [E] at h
  · norm_num [E] at h
  · norm_num [E] at h
  · norm_num [E] at h
  · exact MiddleCurvAssemblyA1890B1974W47.Panel06.checked k t
  · exact MiddleCurvAssemblyA1890B1974W47.Panel07.checked k t
  · exact MiddleCurvAssemblyA1890B1974W47.Panel08.checked k t
  · exact MiddleCurvAssemblyA1890B1974W47.Panel09.checked k t
  · exact MiddleCurvAssemblyA1890B1974W47.Panel10.checked k t
#print axioms all_kept_rows
end MathProofs.SequentialRobustLearning.MiddleMixedHalfA1890B1974W51
