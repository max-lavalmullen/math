import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree048
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree053
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree054:BoxBound ⟨(3/8:ℚ),(1/2:ℚ),(45/32:ℚ),(3/2:ℚ)⟩:=split_d_at ⟨(3/8:ℚ),(1/2:ℚ),(45/32:ℚ),(3/2:ℚ)⟩ (7/16:ℚ) (by norm_num [Rectangle.dc]) tree048 tree053
end
end MathProofs.TwoSureAffineEnvelope
