import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf002
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf003
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree005:BoxBound ⟨(3/8:ℚ),(7/16:ℚ),(39/32:ℚ),(81/64:ℚ)⟩:=(split_d_at ⟨(3/8:ℚ),(7/16:ℚ),(39/32:ℚ),(81/64:ℚ)⟩ (13/32:ℚ) (by norm_num [Rectangle.dc]) (split_v_at ⟨(3/8:ℚ),(13/32:ℚ),(39/32:ℚ),(81/64:ℚ)⟩ (159/128:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(3/8:ℚ),(13/32:ℚ),(39/32:ℚ),(159/128:ℚ)⟩ (25/64:ℚ) (by norm_num [Rectangle.dc]) box0039 box0040) (split_d_at ⟨(3/8:ℚ),(13/32:ℚ),(159/128:ℚ),(81/64:ℚ)⟩ (25/64:ℚ) (by norm_num [Rectangle.dc]) box0041 (split_v_at ⟨(25/64:ℚ),(13/32:ℚ),(159/128:ℚ),(81/64:ℚ)⟩ (321/256:ℚ) (by norm_num [Rectangle.vc]) box0042 box0043))) (split_v_at ⟨(13/32:ℚ),(7/16:ℚ),(39/32:ℚ),(81/64:ℚ)⟩ (159/128:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(13/32:ℚ),(7/16:ℚ),(39/32:ℚ),(159/128:ℚ)⟩ (27/64:ℚ) (by norm_num [Rectangle.dc]) box0044 box0045) (split_d_at ⟨(13/32:ℚ),(7/16:ℚ),(159/128:ℚ),(81/64:ℚ)⟩ (27/64:ℚ) (by norm_num [Rectangle.dc]) (split_v_at ⟨(13/32:ℚ),(27/64:ℚ),(159/128:ℚ),(81/64:ℚ)⟩ (321/256:ℚ) (by norm_num [Rectangle.vc]) box0046 box0047) (split_v_at ⟨(27/64:ℚ),(7/16:ℚ),(159/128:ℚ),(81/64:ℚ)⟩ (321/256:ℚ) (by norm_num [Rectangle.vc]) box0048 box0049))))
end
end MathProofs.TwoSureAffineEnvelope
