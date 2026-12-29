import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree016
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree017
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree018:BoxBound ⟨(13/32:ℚ),(7/16:ℚ),(21/16:ℚ),(87/64:ℚ)⟩:=split_v_at ⟨(13/32:ℚ),(7/16:ℚ),(21/16:ℚ),(87/64:ℚ)⟩ (171/128:ℚ) (by norm_num [Rectangle.vc]) tree016 tree017
end
end MathProofs.TwoSureAffineEnvelope
