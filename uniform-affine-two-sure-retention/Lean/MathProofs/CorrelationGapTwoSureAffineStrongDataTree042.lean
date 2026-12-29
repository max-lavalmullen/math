import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree038
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree041
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree042:BoxBound ⟨(7/16:ℚ),(15/32:ℚ),(177/128:ℚ),(45/32:ℚ)⟩:=split_d_at ⟨(7/16:ℚ),(15/32:ℚ),(177/128:ℚ),(45/32:ℚ)⟩ (29/64:ℚ) (by norm_num [Rectangle.dc]) tree038 tree041
end
end MathProofs.TwoSureAffineEnvelope
