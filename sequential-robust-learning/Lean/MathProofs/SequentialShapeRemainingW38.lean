import MathProofs.SequentialFinalConditionalReductionW37
import MathProofs.SequentialEndpointSignsW37
import MathProofs.SequentialVerifiedLowThrough1050W38
import MathProofs.SequentialBernBendSegA2300B2400PanelCover
import MathProofs.SequentialBernFallSegA3200B3300PanelCover
import MathProofs.SequentialPublishedArticleAssembly

/-! Conditional audit target: both remaining compact signs are hypotheses
until all their panels are kernel-checked. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

private abbrev bBox := Icc (2211/1000 : ℝ) (2212/1000)
private abbrev wBox := Icc (47865/100000 : ℝ) (47877/100000)

theorem paper_of_two_remaining_shape_intervals_w38
    (hCurv : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (24/10:ℝ) (13/5), integratedSaddleJet 2 a b w < 0)
    (hRight : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (13/5:ℝ) (32/10), integratedSaddleJet 1 a b w < 0) :
    publishedMainClaim ∧ publishedComparisonClaim := by
  have H := main_of_missing_intervals_preflight_w37
    (fun _ hb ↦ (wide_gap_pair_certified hb).1)
    (fun _ hb ↦ (wide_gap_pair_certified hb).2)
    checked_endpoint_slope_pair_w37.1 checked_endpoint_slope_pair_w37.2
    (fun _ hb _ hw _ ha ↦ verified_low_through_1050_w38 ha hb hw)
    (by
      intro b hb w hw a ha
      rcases le_total a (2400/1000) with ht | ht
      · exact BernBendSegA2300B2400PanelCover.jet_certified
          ⟨by linarith only [ha.1],ht⟩ hb hw
      · exact hCurv b hb w hw a ⟨by linarith only [ht],ha.2⟩)
    (by
      intro b hb w hw a ha
      rcases le_total a (3200/1000) with ht | ht
      · exact hRight b hb w hw a ⟨ha.1,by linarith only [ht]⟩
      · exact BernFallSegA3200B3300PanelCover.jet_certified
          ⟨ht,by linarith only [ha.2]⟩ hb hw)
  exact ⟨H,publishedComparisonClaim_of_publishedMainClaim H⟩

#print axioms paper_of_two_remaining_shape_intervals_w38
end
end MathProofs.SequentialRobustLearning
