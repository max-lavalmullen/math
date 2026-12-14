import MathProofs.SequentialMiddleMixedSharpCutA2165B2263W54
import MathProofs.SequentialMiddleCurvatureA2165B2263W48Panel06BatchW49
import MathProofs.SequentialMiddleCurvatureA2165B2263W48Panel07BatchW49
import MathProofs.SequentialMiddleCurvatureA2165B2263W48Panel08BatchW49
import MathProofs.SequentialMiddleCurvatureA2165B2263W48Panel09BatchW49
import MathProofs.SequentialMiddleCurvatureA2165B2263W48Panel10BatchW49

open Set
namespace MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2165B2263W54
open DyadicBox
open MathProofs.SequentialRobustLearning.MiddleScalarA2165B2263W48
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem all_kept_rows (p : MiddleCurvTimeW48) (h : E ≤ timeRowIndex p) : KeptRow p := by
  rcases p with ⟨j,k,t⟩
  fin_cases j
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · fin_cases k <;> cases t <;> norm_num [E,timeRowIndex] at h
  · exact MiddleCurvAssemblyA2165B2263W47.Panel06.checked k t
  · exact MiddleCurvAssemblyA2165B2263W47.Panel07.checked k t
  · exact MiddleCurvAssemblyA2165B2263W47.Panel08.checked k t
  · exact MiddleCurvAssemblyA2165B2263W47.Panel09.checked k t
  · exact MiddleCurvAssemblyA2165B2263W47.Panel10.checked k t
#print axioms all_kept_rows
end MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2165B2263W54
