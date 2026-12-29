import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree000
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree061
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree062:BoxBound ⟨(0:ℚ),(1:ℚ),(0:ℚ),(3/2:ℚ)⟩:=split_v_at ⟨(0:ℚ),(1:ℚ),(0:ℚ),(3/2:ℚ)⟩ (3/4:ℚ) (by norm_num [Rectangle.vc]) tree000 tree061
end
end MathProofs.TwoSureAffineEnvelope
