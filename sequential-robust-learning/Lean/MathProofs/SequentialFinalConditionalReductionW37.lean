import MathProofs.SequentialPublishedMovableNumerical
import MathProofs.SequentialDyadicFastNearZeroCertified
import MathProofs.SequentialDyadicShiftStateCertified
import MathProofs.SequentialVerifiedFarAllW37
import MathProofs.SequentialBernFallSegA3300B3400Joined
import MathProofs.SequentialVerifiedBendThrough2300W37
import MathProofs.SequentialVerifiedLeftCoverW36

/-! Conditional preflight, not a certificate of the paper. Hypotheses are explicit. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 2000000

private abbrev bBox := Icc (2211/1000 : ℝ) (2212/1000)
private abbrev wBox := Icc (47865/100000 : ℝ) (47877/100000)

theorem main_of_missing_intervals_preflight_w37
    (hwide₀ : ∀ b ∈ bBox, 0 < contactDifference b (47865/100000))
    (hwide₁ : ∀ b ∈ bBox, contactDifference b (47877/100000) < 0)
    (hs₀ : 0 < contactSlope ⟨2211/1000,by norm_num⟩)
    (hs₁ : contactSlope ⟨2212/1000,by norm_num⟩ < 0)
    (hLow : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (1/5:ℝ) (1050/1000), J a b w < 28/1000)
    (hCurv : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (23/10:ℝ) (13/5), integratedSaddleJet 2 a b w < 0)
    (hRight : ∀ b ∈ bBox, ∀ w ∈ wBox, ∀ a ∈ Icc (13/5:ℝ) (33/10), integratedSaddleJet 1 a b w < 0) :
    publishedMainClaim := by
  apply publishedMainClaim_of_movable_numeric_signs (L:=28/1000) (M:=1050/1000) (N:=3400/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hwide₀ hwide₁ hs₀ hs₁
  · intro b hb w hw a ha
    obtain ⟨_,_,_,_,hW⟩ := ShortLiterals.parameterBoxes hb hw
    rw [←(hasDerivAt_J_eval a b w hW).deriv]
    exact NearZero.gaussian_derivative_near_zero_neg_fast ⟨ha.1.le,ha.2⟩ hb hw
  · intro b hb w hw a ha
    rcases le_total a (23/10) with ht | ht
    · exact verified_bend_through_2300_w37 ⟨by linarith only [ha.1],by linarith only [ht]⟩ hb hw
    · exact hCurv b hb w hw a ⟨ht,ha.2.le⟩
  · intro b hb w hw a ha
    exact verified_left_shoulder_w36 ⟨ha.1.le,by linarith only [ha.2]⟩ hb hw
  · intro b hb w hw a ha
    rcases le_total a (3300/1000) with ht | ht
    · exact hRight b hb w hw a ⟨ha.1.le,by linarith only [ht]⟩
    · exact BernFallSegA3300B3400Joined.jet_certified ⟨ht,ha.2.le⟩ hb hw
  · intro b hb w hw a ha
    rcases ha with ha|ha
    · exact hLow b hb w hw a ha
    · exact verified_far_unbounded_w37 ha.1 hb hw
  · exact fun _ hb _ hw ↦ ShiftStateRows.state_cutoff_certified hb hw

#print axioms main_of_missing_intervals_preflight_w37
end
end MathProofs.SequentialRobustLearning
