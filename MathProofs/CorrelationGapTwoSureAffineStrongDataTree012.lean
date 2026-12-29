import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree004
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree011
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree012:BoxBound ⟨(3/8:ℚ),(1/2:ℚ),(9/8:ℚ),(21/16:ℚ)⟩:=split_v_at ⟨(3/8:ℚ),(1/2:ℚ),(9/8:ℚ),(21/16:ℚ)⟩ (39/32:ℚ) (by norm_num [Rectangle.vc]) tree004 tree011
end
end MathProofs.TwoSureAffineEnvelope
