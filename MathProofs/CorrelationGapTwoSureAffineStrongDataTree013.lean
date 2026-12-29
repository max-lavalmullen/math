import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree003
import MathProofs.CorrelationGapTwoSureAffineStrongDataTree012
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree013:BoxBound ⟨(1/4:ℚ),(1/2:ℚ),(9/8:ℚ),(21/16:ℚ)⟩:=split_d_at ⟨(1/4:ℚ),(1/2:ℚ),(9/8:ℚ),(21/16:ℚ)⟩ (3/8:ℚ) (by norm_num [Rectangle.dc]) tree003 tree012
end
end MathProofs.TwoSureAffineEnvelope
