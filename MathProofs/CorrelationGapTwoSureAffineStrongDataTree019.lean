import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree015
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree018
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree019:BoxBound ⟨(3/8:ℚ),(7/16:ℚ),(21/16:ℚ),(87/64:ℚ)⟩:=split_d_at ⟨(3/8:ℚ),(7/16:ℚ),(21/16:ℚ),(87/64:ℚ)⟩ (13/32:ℚ) (by norm_num [Rectangle.dc]) tree015 tree018
end
end MathProofs.TwoSureAffineEnvelope
