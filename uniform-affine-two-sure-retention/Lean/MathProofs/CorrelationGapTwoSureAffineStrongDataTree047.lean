import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree021
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree046
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree047:BoxBound ⟨(3/8:ℚ),(1/2:ℚ),(21/16:ℚ),(45/32:ℚ)⟩:=split_d_at ⟨(3/8:ℚ),(1/2:ℚ),(21/16:ℚ),(45/32:ℚ)⟩ (7/16:ℚ) (by norm_num [Rectangle.dc]) tree021 tree046
end
end MathProofs.TwoSureAffineEnvelope
