import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree019
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree020
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree021:BoxBound ⟨(3/8:ℚ),(7/16:ℚ),(21/16:ℚ),(45/32:ℚ)⟩:=split_v_at ⟨(3/8:ℚ),(7/16:ℚ),(21/16:ℚ),(45/32:ℚ)⟩ (87/64:ℚ) (by norm_num [Rectangle.vc]) tree019 tree020
end
end MathProofs.TwoSureAffineEnvelope
