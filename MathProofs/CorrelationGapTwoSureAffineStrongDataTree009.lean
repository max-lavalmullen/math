import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree005
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree008
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree009:BoxBound ⟨(3/8:ℚ),(7/16:ℚ),(39/32:ℚ),(21/16:ℚ)⟩:=split_v_at ⟨(3/8:ℚ),(7/16:ℚ),(39/32:ℚ),(21/16:ℚ)⟩ (81/64:ℚ) (by norm_num [Rectangle.vc]) tree005 tree008
end
end MathProofs.TwoSureAffineEnvelope
