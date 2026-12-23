import MathProofs.SequentialAppendixNearFinalW40
import MathProofs.SequentialAppendixRiskAnchorsW38
import MathProofs.SequentialAppendixGapMarginsCertifiedW34
import MathProofs.SequentialDyadicShortCertified
import MathProofs.SequentialSlopeEntropyLeftW33Certified
import MathProofs.SequentialSlopeEntropyRightW33Certified

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

abbrev AppendixB_W40 := Icc (2211/1000:ℝ) (2212/1000)
abbrev AppendixW_W40 := Icc (47865/100000:ℝ) (47877/100000)
abbrev AppendixL_W40 := Icc (4787015/10000000:ℝ) (4787024/10000000)
abbrev AppendixR_W40 := Icc (4787196/10000000:ℝ) (4787206/10000000)

/-- Original outward-rounded Appendix table and the six narrow endpoint tests.
Partition counts in the paper are implementation details, not hypotheses. -/
structure PublishedAppendixNumericalW40 : Prop where
  wide_gaps : ∀ b ∈ AppendixB_W40,
    165/10^8 < contactDifference b (47865/100000) ∧
    contactDifference b (47877/100000) < -(126/10^8)
  zero_risk : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
    (285010:ℝ)/10^7 < J 0 b w ∧ J 0 b w < (285642:ℝ)/10^7
  near_decrease : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, ∀ a ∈ Icc (0:ℝ) (1/5),
    integratedSaddleJet 1 a b w < -(5264:ℝ)/10^5
  central_curvature : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
    ∀ a ∈ Icc (9/5:ℝ) (27/10), integratedSaddleJet 2 a b w < -(527:ℝ)/10^5
  off_center_risk : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
    ∀ a ∈ (Icc (1/5:ℝ) (9/5) ∪ Icc (27/10) (11/2)), J a b w < (27689:ℝ)/10^6
  high_state : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
    saddleStateError (11/2) b w < (246681:ℝ)/10^7
  narrow_gaps :
    (718/10^10 < contactDifference (2211/1000) (4787015/10000000)) ∧
    (contactDifference (2211/1000) (4787024/10000000) < -(789/10^10)) ∧
    (788/10^10 < contactDifference (2212/1000) (4787196/10000000)) ∧
    (contactDifference (2212/1000) (4787206/10000000) < -(913/10^10))
  narrow_left_slope : ∀ w ∈ AppendixL_W40,
    (770:ℝ)/10^8 < integratedSaddleJet 1 (2211/1000) (2211/1000) w
  narrow_right_slope : ∀ w ∈ AppendixR_W40,
    integratedSaddleJet 1 (2212/1000) (2212/1000) w < -(171:ℝ)/10^7

theorem appendix_original_scope_of_remaining_rows_w40
    (hC : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, ∀ a ∈ Icc (9/5:ℝ) (27/10),
      integratedSaddleJet 2 a b w < -(527:ℝ)/10^5)
    (hL : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, J (1800/1000) b w < (27689:ℝ)/10^6)
    (hR : ∀ b ∈ AppendixB_W40, J (2700/1000) b (47865/100000) < (27689:ℝ)/10^6)
    (hFall : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, ∀ a ∈ Ioo (27/10:ℝ) (17/5),
      integratedSaddleJet 1 a b w < 0)
    (hState : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
      saddleStateError (11/2) b w < (246681:ℝ)/10^7) :
    PublishedAppendixNumericalW40 := by
  refine ⟨fun _ hb ↦ appendix_wide_gap_margins_certified hb,
    fun _ hb _ hw ↦ ShortLiterals.zero_trial_risk_certified hb hw,
    fun _ hb _ hw _ ha ↦ appendix_near_slope_original_w40 ha hb hw,
    hC, ?_, hState, appendix_narrow_gap_margins_certified, ?_, ?_⟩
  · intro b hb w hw a ha
    rcases ha with ha|ha
    · exact appendix_left_risk_from_point_w38
        ⟨by linarith only [ha.1],by linarith only [ha.2]⟩ hb hw (hL b hb w hw)
    · exact appendix_right_risk_from_point_w38
        ⟨by linarith only [ha.1],ha.2⟩ hb hw
        (fun t ht ↦ hFall b hb w hw t ⟨by linarith only [ht.1],by linarith only [ht.2]⟩) (hR b hb)
  · exact SlopeEntropyLeftW33.slope_entropy_certified
  · exact SlopeEntropyRightW33.slope_entropy_certified

#print axioms appendix_original_scope_of_remaining_rows_w40
end
end MathProofs.SequentialRobustLearning
