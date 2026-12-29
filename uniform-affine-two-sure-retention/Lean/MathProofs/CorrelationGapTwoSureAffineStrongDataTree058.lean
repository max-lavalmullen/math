import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree002
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree057
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree058:BoxBound ⟨(0:ℚ),(1/2:ℚ),(9/8:ℚ),(3/2:ℚ)⟩:=split_d_at ⟨(0:ℚ),(1/2:ℚ),(9/8:ℚ),(3/2:ℚ)⟩ (1/4:ℚ) (by norm_num [Rectangle.dc]) tree002 tree057
end
end MathProofs.TwoSureAffineEnvelope
