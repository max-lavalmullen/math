import MathProofs.SequentialShapeRemainingW38
import MathProofs.SequentialBernBendSegA2400B2500PanelCover

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

private abbrev bBox := Icc (2211/1000 : ℝ) (2212/1000)
private abbrev wBox := Icc (47865/100000 : ℝ) (47877/100000)

theorem paper_of_shape_after_2500_w38
    (hCurv : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (25/10:ℝ) (13/5), integratedSaddleJet 2 a b w < 0)
    (hRight : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (13/5:ℝ) (32/10), integratedSaddleJet 1 a b w < 0) :
    publishedMainClaim ∧ publishedComparisonClaim := by
  apply paper_of_two_remaining_shape_intervals_w38 _ hRight
  intro b hb w hw a ha
  rcases le_total a (2500/1000) with ht | ht
  · exact BernBendSegA2400B2500PanelCover.jet_certified ⟨by linarith only [ha.1],ht⟩ hb hw
  · exact hCurv b hb w hw a ⟨by linarith only [ht],ha.2⟩

#print axioms paper_of_shape_after_2500_w38
end
end MathProofs.SequentialRobustLearning
