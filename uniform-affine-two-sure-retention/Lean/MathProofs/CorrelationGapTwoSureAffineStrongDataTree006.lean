import MathProofs.CorrelationGapTwoSureAffineSplitAt
import MathProofs.CorrelationGapTwoSureAffineStrongDataLeaf003
namespace MathProofs.TwoSureAffineEnvelope
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tree006:BoxBound ⟨(3/8:ℚ),(13/32:ℚ),(81/64:ℚ),(21/16:ℚ)⟩:=(split_v_at ⟨(3/8:ℚ),(13/32:ℚ),(81/64:ℚ),(21/16:ℚ)⟩ (165/128:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(3/8:ℚ),(13/32:ℚ),(81/64:ℚ),(165/128:ℚ)⟩ (25/64:ℚ) (by norm_num [Rectangle.dc]) box0050 (split_v_at ⟨(25/64:ℚ),(13/32:ℚ),(81/64:ℚ),(165/128:ℚ)⟩ (327/256:ℚ) (by norm_num [Rectangle.vc]) box0051 box0052)) (split_d_at ⟨(3/8:ℚ),(13/32:ℚ),(165/128:ℚ),(21/16:ℚ)⟩ (25/64:ℚ) (by norm_num [Rectangle.dc]) box0053 (split_v_at ⟨(25/64:ℚ),(13/32:ℚ),(165/128:ℚ),(21/16:ℚ)⟩ (333/256:ℚ) (by norm_num [Rectangle.vc]) (split_d_at ⟨(25/64:ℚ),(13/32:ℚ),(165/128:ℚ),(333/256:ℚ)⟩ (51/128:ℚ) (by norm_num [Rectangle.dc]) box0054 box0055) (split_d_at ⟨(25/64:ℚ),(13/32:ℚ),(333/256:ℚ),(21/16:ℚ)⟩ (51/128:ℚ) (by norm_num [Rectangle.dc]) box0056 box0057))))
end
end MathProofs.TwoSureAffineEnvelope
