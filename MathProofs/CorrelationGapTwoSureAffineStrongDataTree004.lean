import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf001
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf002
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree004:BoxBound ⟨(3/8:ℚ),(1/2:ℚ),(9/8:ℚ),(39/32:ℚ)⟩:=(split_d_at ⟨(3/8:ℚ),(1/2:ℚ),(9/8:ℚ),(39/32:ℚ)⟩ (7/16:ℚ) (by norm_num [Rectangle.dc]) (split_v_at ⟨(3/8:ℚ),(7/16:ℚ),(9/8:ℚ),(39/32:ℚ)⟩ (75/64:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(3/8:ℚ),(7/16:ℚ),(9/8:ℚ),(75/64:ℚ)⟩ (13/32:ℚ) (by norm_num [Rectangle.dc]) box0030 box0031) (split_d_at ⟨(3/8:ℚ),(7/16:ℚ),(75/64:ℚ),(39/32:ℚ)⟩ (13/32:ℚ) (by norm_num [Rectangle.dc]) (split_v_at ⟨(3/8:ℚ),(13/32:ℚ),(75/64:ℚ),(39/32:ℚ)⟩ (153/128:ℚ) (by norm_num [Rectangle.vc]) box0032 box0033) (split_v_at ⟨(13/32:ℚ),(7/16:ℚ),(75/64:ℚ),(39/32:ℚ)⟩ (153/128:ℚ) (by norm_num [Rectangle.vc]) box0034 box0035))) (split_v_at ⟨(7/16:ℚ),(1/2:ℚ),(9/8:ℚ),(39/32:ℚ)⟩ (75/64:ℚ) (by norm_num [Rectangle.vc]) box0036 (split_d_at ⟨(7/16:ℚ),(1/2:ℚ),(75/64:ℚ),(39/32:ℚ)⟩ (15/32:ℚ) (by norm_num [Rectangle.dc]) box0037 box0038)))
end
end MathProofs.TwoSureAffineEnvelope
