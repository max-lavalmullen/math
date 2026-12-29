import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf006
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree014:BoxBound ⟨(1/4:ℚ),(3/8:ℚ),(21/16:ℚ),(3/2:ℚ)⟩:=(split_v_at ⟨(1/4:ℚ),(3/8:ℚ),(21/16:ℚ),(3/2:ℚ)⟩ (45/32:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(1/4:ℚ),(3/8:ℚ),(21/16:ℚ),(45/32:ℚ)⟩ (5/16:ℚ) (by norm_num [Rectangle.dc]) box0099 (split_v_at ⟨(5/16:ℚ),(3/8:ℚ),(21/16:ℚ),(45/32:ℚ)⟩ (87/64:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(5/16:ℚ),(3/8:ℚ),(21/16:ℚ),(87/64:ℚ)⟩ (11/32:ℚ) (by norm_num [Rectangle.dc]) box0100 box0101) box0102)) box0103)
end
end MathProofs.TwoSureAffineEnvelope
