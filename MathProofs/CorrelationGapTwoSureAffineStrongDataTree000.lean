import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf000
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree000:BoxBound ⟨(0:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)⟩:=(split_d_at ⟨(0:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)⟩ (1/2:ℚ) (by norm_num [Rectangle.dc]) (split_v_at ⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(3/4:ℚ)⟩ (3/8:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(3/8:ℚ)⟩ (1/4:ℚ) (by norm_num [Rectangle.dc]) (split_v_at ⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(3/8:ℚ)⟩ (3/16:ℚ) (by norm_num [Rectangle.vc]) box0000 box0001) box0002) (split_d_at ⟨(0:ℚ),(1/2:ℚ),(3/8:ℚ),(3/4:ℚ)⟩ (1/4:ℚ) (by norm_num [Rectangle.dc]) box0003 (split_v_at ⟨(1/4:ℚ),(1/2:ℚ),(3/8:ℚ),(3/4:ℚ)⟩ (9/16:ℚ) (by norm_num [Rectangle.vc]) box0004 box0005))) (split_v_at ⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)⟩ (3/8:ℚ) (by norm_num [Rectangle.vc]) box0006 box0007))
end
end MathProofs.TwoSureAffineEnvelope
