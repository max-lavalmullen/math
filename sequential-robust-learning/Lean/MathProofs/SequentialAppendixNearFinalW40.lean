import MathProofs.SequentialAppendixNearMarginW38
import MathProofs.SequentialBernFallSegA200B200PanelCover
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem appendix_near_slope_original_w40 {a b w : ℝ}
    (ha : a ∈ Icc (0:ℝ) (1/5))
    (hb : b ∈ Icc (2211/1000 : ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000 : ℝ) (47877/100000)) :
    integratedSaddleJet 1 a b w < -(5264:ℝ)/10^5 := by
  apply appendix_near_slope_of_point_w38 ha hb hw
  have h := BernFallSegA200B200PanelCover.jet_certified (a := (1/5:ℝ))
    (by constructor <;> norm_num) hb hw
  linarith only [h]

#print axioms appendix_near_slope_original_w40
end
end MathProofs.SequentialRobustLearning
