import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf006
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree015:BoxBound ⟨(3/8:ℚ),(13/32:ℚ),(21/16:ℚ),(87/64:ℚ)⟩:=(split_v_at ⟨(3/8:ℚ),(13/32:ℚ),(21/16:ℚ),(87/64:ℚ)⟩ (171/128:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(3/8:ℚ),(13/32:ℚ),(21/16:ℚ),(171/128:ℚ)⟩ (25/64:ℚ) (by norm_num [Rectangle.dc]) box0104 (split_v_at ⟨(25/64:ℚ),(13/32:ℚ),(21/16:ℚ),(171/128:ℚ)⟩ (339/256:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(25/64:ℚ),(13/32:ℚ),(21/16:ℚ),(339/256:ℚ)⟩ (51/128:ℚ) (by norm_num [Rectangle.dc]) box0105 box0106) box0107)) (split_d_at ⟨(3/8:ℚ),(13/32:ℚ),(171/128:ℚ),(87/64:ℚ)⟩ (25/64:ℚ) (by norm_num [Rectangle.dc]) box0108 (split_v_at ⟨(25/64:ℚ),(13/32:ℚ),(171/128:ℚ),(87/64:ℚ)⟩ (345/256:ℚ) (by norm_num [Rectangle.vc]) box0109 box0110)))
end
end MathProofs.TwoSureAffineEnvelope
