import MathProofs.SequentialNearSlopeMarginW38
import MathProofs.SequentialBernBendUpSegA0B200PanelCover

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem appendix_near_slope_of_point_w38 {a b w : ℝ}
    (ha : a ∈ Icc (0:ℝ) (1/5))
    (hb : b ∈ Icc (2211/1000 : ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000 : ℝ) (47877/100000))
    (hP : integratedSaddleJet 1 (1/5) b w < -(5264:ℝ)/10^5) :
    integratedSaddleJet 1 a b w < -(5264:ℝ)/10^5 := by
  obtain ⟨_,_,_,_,hw0⟩ := ShortLiterals.parameterBoxes hb hw
  apply near_slope_margin_from_endpoint_w38 ha hw0 _ hP
  intro t ht
  exact BernBendUpSegA0B200PanelCover.jet_certified
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩ hb hw

#print axioms appendix_near_slope_of_point_w38
end
end MathProofs.SequentialRobustLearning
