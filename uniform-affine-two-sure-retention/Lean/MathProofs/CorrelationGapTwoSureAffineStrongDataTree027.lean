import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree025
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree026
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree027:BoxBound ⟨(7/16:ℚ),(15/32:ℚ),(171/128:ℚ),(87/64:ℚ)⟩:=split_d_at ⟨(7/16:ℚ),(15/32:ℚ),(171/128:ℚ),(87/64:ℚ)⟩ (29/64:ℚ) (by norm_num [Rectangle.dc]) tree025 tree026
end
end MathProofs.TwoSureAffineEnvelope
