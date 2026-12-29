import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree014
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree055
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree056:BoxBound ⟨(1/4:ℚ),(1/2:ℚ),(21/16:ℚ),(3/2:ℚ)⟩:=split_d_at ⟨(1/4:ℚ),(1/2:ℚ),(21/16:ℚ),(3/2:ℚ)⟩ (3/8:ℚ) (by norm_num [Rectangle.dc]) tree014 tree055
end
end MathProofs.TwoSureAffineEnvelope
