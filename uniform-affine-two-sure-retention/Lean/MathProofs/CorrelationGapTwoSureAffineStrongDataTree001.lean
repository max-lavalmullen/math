import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf000
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf001
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree001:BoxBound ⟨(0:ℚ),(1/2:ℚ),(3/4:ℚ),(9/8:ℚ)⟩:=(split_d_at ⟨(0:ℚ),(1/2:ℚ),(3/4:ℚ),(9/8:ℚ)⟩ (1/4:ℚ) (by norm_num [Rectangle.dc]) (split_v_at ⟨(0:ℚ),(1/4:ℚ),(3/4:ℚ),(9/8:ℚ)⟩ (15/16:ℚ) (by norm_num [Rectangle.vc]) box0008 box0009) (split_v_at ⟨(1/4:ℚ),(1/2:ℚ),(3/4:ℚ),(9/8:ℚ)⟩ (15/16:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(1/4:ℚ),(1/2:ℚ),(3/4:ℚ),(15/16:ℚ)⟩ (3/8:ℚ) (by norm_num [Rectangle.dc]) box0010 box0011) (split_d_at ⟨(1/4:ℚ),(1/2:ℚ),(15/16:ℚ),(9/8:ℚ)⟩ (3/8:ℚ) (by norm_num [Rectangle.dc]) (split_v_at ⟨(1/4:ℚ),(3/8:ℚ),(15/16:ℚ),(9/8:ℚ)⟩ (33/32:ℚ) (by norm_num [Rectangle.vc]) box0012 (split_d_at ⟨(1/4:ℚ),(3/8:ℚ),(33/32:ℚ),(9/8:ℚ)⟩ (5/16:ℚ) (by norm_num [Rectangle.dc]) box0013 box0014)) (split_v_at ⟨(3/8:ℚ),(1/2:ℚ),(15/16:ℚ),(9/8:ℚ)⟩ (33/32:ℚ) (by norm_num [Rectangle.vc]) box0015 (split_d_at ⟨(3/8:ℚ),(1/2:ℚ),(33/32:ℚ),(9/8:ℚ)⟩ (7/16:ℚ) (by norm_num [Rectangle.dc]) box0016 box0017)))))
end
end MathProofs.TwoSureAffineEnvelope
