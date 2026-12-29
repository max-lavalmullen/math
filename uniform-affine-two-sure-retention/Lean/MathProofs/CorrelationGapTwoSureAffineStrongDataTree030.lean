import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree028
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree029
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree030:BoxBound ⟨(7/16:ℚ),(1/2:ℚ),(21/16:ℚ),(87/64:ℚ)⟩:=split_d_at ⟨(7/16:ℚ),(1/2:ℚ),(21/16:ℚ),(87/64:ℚ)⟩ (15/32:ℚ) (by norm_num [Rectangle.dc]) tree028 tree029
end
end MathProofs.TwoSureAffineEnvelope
