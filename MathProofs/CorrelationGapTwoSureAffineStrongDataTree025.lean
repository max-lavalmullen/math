import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree023
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree024
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree025:BoxBound ⟨(7/16:ℚ),(29/64:ℚ),(171/128:ℚ),(87/64:ℚ)⟩:=split_v_at ⟨(7/16:ℚ),(29/64:ℚ),(171/128:ℚ),(87/64:ℚ)⟩ (345/256:ℚ) (by norm_num [Rectangle.vc]) tree023 tree024
end
end MathProofs.TwoSureAffineEnvelope
