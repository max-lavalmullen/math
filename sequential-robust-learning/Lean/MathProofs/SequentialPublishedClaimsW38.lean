import MathProofs.SequentialShapeLastRightW38
import MathProofs.SequentialBernFallSegA2600B2700PanelCover
import MathProofs.SequentialBernFallSegA2700B2800PanelCover
import MathProofs.SequentialBernFallSegA2800B3000PanelCover

/-! Prewritten final assembly, not yet verified. Its imports are the
three actual right-side certificates, not assumptions. Compile only
after all three have passed. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem paper_published_claims_w38 : publishedMainClaim ∧ publishedComparisonClaim := by
  apply paper_of_last_right_range_w38
  intro b hb w hw a ha
  rcases le_total a (2700/1000) with ht | ht
  · exact BernFallSegA2600B2700PanelCover.jet_certified
      ⟨by linarith only [ha.1],ht⟩ hb hw
  · rcases le_total a (2800/1000) with hu | hu
    · exact BernFallSegA2700B2800PanelCover.jet_certified ⟨ht,hu⟩ hb hw
    · exact BernFallSegA2800B3000PanelCover.jet_certified
        ⟨hu,by linarith only [ha.2]⟩ hb hw

#print axioms paper_published_claims_w38
end
end MathProofs.SequentialRobustLearning
