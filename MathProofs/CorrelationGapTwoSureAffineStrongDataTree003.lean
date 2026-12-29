import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf001
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree003:BoxBound ⟨(1/4:ℚ),(3/8:ℚ),(9/8:ℚ),(21/16:ℚ)⟩:=(split_v_at ⟨(1/4:ℚ),(3/8:ℚ),(9/8:ℚ),(21/16:ℚ)⟩ (39/32:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(1/4:ℚ),(3/8:ℚ),(9/8:ℚ),(39/32:ℚ)⟩ (5/16:ℚ) (by norm_num [Rectangle.dc]) box0019 (split_v_at ⟨(5/16:ℚ),(3/8:ℚ),(9/8:ℚ),(39/32:ℚ)⟩ (75/64:ℚ) (by norm_num [Rectangle.vc]) box0020 (split_d_at ⟨(5/16:ℚ),(3/8:ℚ),(75/64:ℚ),(39/32:ℚ)⟩ (11/32:ℚ) (by norm_num [Rectangle.dc]) box0021 box0022))) (split_d_at ⟨(1/4:ℚ),(3/8:ℚ),(39/32:ℚ),(21/16:ℚ)⟩ (5/16:ℚ) (by norm_num [Rectangle.dc]) box0023 (split_v_at ⟨(5/16:ℚ),(3/8:ℚ),(39/32:ℚ),(21/16:ℚ)⟩ (81/64:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(5/16:ℚ),(3/8:ℚ),(39/32:ℚ),(81/64:ℚ)⟩ (11/32:ℚ) (by norm_num [Rectangle.dc]) box0024 (split_v_at ⟨(11/32:ℚ),(3/8:ℚ),(39/32:ℚ),(81/64:ℚ)⟩ (159/128:ℚ) (by norm_num [Rectangle.vc]) box0025 box0026)) (split_d_at ⟨(5/16:ℚ),(3/8:ℚ),(81/64:ℚ),(21/16:ℚ)⟩ (11/32:ℚ) (by norm_num [Rectangle.dc]) box0027 (split_v_at ⟨(11/32:ℚ),(3/8:ℚ),(81/64:ℚ),(21/16:ℚ)⟩ (165/128:ℚ) (by norm_num [Rectangle.vc]) box0028 box0029)))))
end
end MathProofs.TwoSureAffineEnvelope
