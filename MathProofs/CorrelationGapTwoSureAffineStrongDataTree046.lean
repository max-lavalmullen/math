import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree030
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree045
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree046:BoxBound ⟨(7/16:ℚ),(1/2:ℚ),(21/16:ℚ),(45/32:ℚ)⟩:=split_v_at ⟨(7/16:ℚ),(1/2:ℚ),(21/16:ℚ),(45/32:ℚ)⟩ (87/64:ℚ) (by norm_num [Rectangle.vc]) tree030 tree045
end
end MathProofs.TwoSureAffineEnvelope
