import MathProofs.SequentialMiddleMixedSharpCutA2263B2353W54
import MathProofs.SequentialMiddleCurvatureA2263B2353W48Panel06BatchW49
import MathProofs.SequentialMiddleCurvatureA2263B2353W48Panel07BatchW49
import MathProofs.SequentialMiddleCurvatureA2263B2353W48Panel08BatchW49
import MathProofs.SequentialMiddleCurvatureA2263B2353W48Panel09BatchW49
import MathProofs.SequentialMiddleCurvatureA2263B2353W48Panel10BatchW49

open Set
namespace MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2263B2353W54
open DyadicBox
open MathProofs.SequentialRobustLearning.MiddleScalarA2263B2353W48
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
  · exact MiddleCurvAssemblyA2263B2353W47.Panel06.checked k t
  · exact MiddleCurvAssemblyA2263B2353W47.Panel07.checked k t
  · exact MiddleCurvAssemblyA2263B2353W47.Panel08.checked k t
  · exact MiddleCurvAssemblyA2263B2353W47.Panel09.checked k t
  · exact MiddleCurvAssemblyA2263B2353W47.Panel10.checked k t
#print axioms all_kept_rows
end MathProofs.SequentialRobustLearning.MiddleMixedSharpCutA2263B2353W54
