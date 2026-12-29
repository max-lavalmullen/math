import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree009
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree010
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree011:BoxBound ⟨(3/8:ℚ),(1/2:ℚ),(39/32:ℚ),(21/16:ℚ)⟩:=split_d_at ⟨(3/8:ℚ),(1/2:ℚ),(39/32:ℚ),(21/16:ℚ)⟩ (7/16:ℚ) (by norm_num [Rectangle.dc]) tree009 tree010
end
end MathProofs.TwoSureAffineEnvelope
