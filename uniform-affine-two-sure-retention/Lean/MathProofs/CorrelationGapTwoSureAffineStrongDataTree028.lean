import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree022
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree027
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree028:BoxBound ⟨(7/16:ℚ),(15/32:ℚ),(21/16:ℚ),(87/64:ℚ)⟩:=split_v_at ⟨(7/16:ℚ),(15/32:ℚ),(21/16:ℚ),(87/64:ℚ)⟩ (171/128:ℚ) (by norm_num [Rectangle.vc]) tree022 tree027
end
end MathProofs.TwoSureAffineEnvelope
