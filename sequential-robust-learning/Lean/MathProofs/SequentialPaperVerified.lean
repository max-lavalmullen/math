import MathProofs.SequentialPrintedAppendixW50
import MathProofs.SequentialPublishedHistoryValueW49
import MathProofs.SequentialPublishedClaimsW38
import MathProofs.SequentialAppendixRightShapeW40
import MathProofs.SequentialAdaptiveAppendixCurvatureFinalW58
import MathProofs.SequentialCompactRiskA1800W50PackedComplete
import MathProofs.SequentialCompactRiskA2700W50PackedComplete
import MathProofs.SequentialLongHighStateW44PackedComplete

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

/-- The complete explicit outward-rounded numerical claims in the original Appendix. -/
theorem published_appendix_verified : PublishedAppendixNumericalW40 := by
  apply appendix_original_scope_of_four_numeric_blocks_w40
  · intro b hb w hw a ha
    have ha' : a ∈ Icc ((18:ℝ)/10) (27/10) := by
      convert ha using 1 <;> norm_num
    exact SequentialAdaptiveAppendixCurvatureFinalW58.original_global_curvature a ha' b hb w hw
  · intro b hb w hw
    exact CompactRiskA1800W50.complete_original_bound hb hw
  · intro b hb
    exact CompactRiskA2700W50.complete_original_bound hb (by
      constructor <;> norm_num)
  · intro b hb w hw
    exact LongHighStateW44.complete_original_bound hb hw

/-- The exact printed table expressed with the actual derivatives and state-error integral. -/
theorem published_appendix_table_verified : SequentialPrintedAppendixW50 :=
  sequential_printed_appendix_iff_w50.mpr published_appendix_verified

/-- Both original headline claims and the original Appendix numerical statements. -/
theorem published_sequential_paper_verified :
    (publishedMainClaim ∧ publishedComparisonClaim) ∧ PublishedAppendixNumericalW40 :=
  ⟨paper_published_claims_w38, published_appendix_verified⟩

#print axioms published_history_count_reduction_w49
#print axioms published_ordered_history_limit_w49
#print axioms published_appendix_verified
#print axioms published_appendix_table_verified
#print axioms published_sequential_paper_verified
end
end MathProofs.SequentialRobustLearning
