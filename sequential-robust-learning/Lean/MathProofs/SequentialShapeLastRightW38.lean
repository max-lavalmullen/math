import MathProofs.SequentialShapeAfter2500W38
import MathProofs.SequentialBernBendSegA2500B2600PanelCover
import MathProofs.SequentialBernFallSegA3000B3200PanelCover

/-! Conditional source audit: only three compact right-side slabs
remain; no assertion is made until their actual hypotheses are supplied. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

private abbrev bBox := Icc (2211/1000 : ℝ) (2212/1000)
private abbrev wBox := Icc (47865/100000 : ℝ) (47877/100000)

theorem paper_of_last_right_range_w38
    (hRight : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (13/5:ℝ) 3, integratedSaddleJet 1 a b w < 0) :
    publishedMainClaim ∧ publishedComparisonClaim := by
  apply paper_of_shape_after_2500_w38
  · intro b hb w hw a ha
    exact BernBendSegA2500B2600PanelCover.jet_certified
      ⟨by linarith only [ha.1],by linarith only [ha.2]⟩ hb hw
  · intro b hb w hw a ha
    rcases le_total a 3 with ht | ht
    · exact hRight b hb w hw a ⟨ha.1,ht⟩
    · exact BernFallSegA3000B3200PanelCover.jet_certified
        ⟨by linarith only [ht],by linarith only [ha.2]⟩ hb hw

#print axioms paper_of_last_right_range_w38
end
end MathProofs.SequentialRobustLearning
