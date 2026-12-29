import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree059
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree060
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree061:BoxBound ⟨(0:ℚ),(1:ℚ),(3/4:ℚ),(3/2:ℚ)⟩:=split_d_at ⟨(0:ℚ),(1:ℚ),(3/4:ℚ),(3/2:ℚ)⟩ (1/2:ℚ) (by norm_num [Rectangle.dc]) tree059 tree060
end
end MathProofs.TwoSureAffineEnvelope
