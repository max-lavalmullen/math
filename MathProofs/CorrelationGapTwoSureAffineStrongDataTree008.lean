import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree006
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree007
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree008:BoxBound ⟨(3/8:ℚ),(7/16:ℚ),(81/64:ℚ),(21/16:ℚ)⟩:=split_d_at ⟨(3/8:ℚ),(7/16:ℚ),(81/64:ℚ),(21/16:ℚ)⟩ (13/32:ℚ) (by norm_num [Rectangle.dc]) tree006 tree007
end
end MathProofs.TwoSureAffineEnvelope
