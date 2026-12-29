import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree001
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree058
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree059:BoxBound ⟨(0:ℚ),(1/2:ℚ),(3/4:ℚ),(3/2:ℚ)⟩:=split_v_at ⟨(0:ℚ),(1/2:ℚ),(3/4:ℚ),(3/2:ℚ)⟩ (9/8:ℚ) (by norm_num [Rectangle.vc]) tree001 tree058
end
end MathProofs.TwoSureAffineEnvelope
