import MathProofs.SequentialAppendixOriginalScopeW40
import MathProofs.SequentialGaussianStateAppendix

open Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

/-- Half-line integral in the paper's Appendix, with its time Jacobian. -/
def printedStateErrorW50 (a b w : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, ∫ z in Ioi (0:ℝ), appendixStateKernel a b w u z

/-- The printed table and the following four gap / two slope checks.
    Use actual derivatives of the risk, not names from the numerical evaluator. -/
structure SequentialPrintedAppendixW50 : Prop where
  weightLow : ∀ b ∈ AppendixB_W40,
    (165:ℝ)/10^8 < J b b (47865/100000)-J 0 b (47865/100000)
  weightHigh : ∀ b ∈ AppendixB_W40,
    J b b (47877/100000)-J 0 b (47877/100000) < -(126/10^8)
  zero : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
    (285010:ℝ)/10^7 < J 0 b w ∧ J 0 b w < (285642:ℝ)/10^7
  near : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, ∀ a ∈ Icc (0:ℝ) (1/5),
    deriv (fun x ↦ J x b w) a < -(5264:ℝ)/10^5
  center : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, ∀ a ∈ Icc (9/5:ℝ) (27/10),
    deriv (deriv (fun x ↦ J x b w)) a < -(527:ℝ)/10^5
  outside : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
    ∀ a ∈ Icc (1/5:ℝ) (9/5) ∪ Icc (27/10) (11/2),
    J a b w < (27689:ℝ)/10^6
  state : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
    printedStateErrorW50 (11/2) b w < (246681:ℝ)/10^7
  leftLowerGap :
    (718:ℝ)/10^10 < J (2211/1000) (2211/1000) (4787015/10000000) -
      J 0 (2211/1000) (4787015/10000000)
  leftUpperGap :
    J (2211/1000) (2211/1000) (4787024/10000000) -
      J 0 (2211/1000) (4787024/10000000) < -(789/10^10)
  rightLowerGap :
    (788:ℝ)/10^10 < J (2212/1000) (2212/1000) (4787196/10000000) -
      J 0 (2212/1000) (4787196/10000000)
  rightUpperGap :
    J (2212/1000) (2212/1000) (4787206/10000000) -
      J 0 (2212/1000) (4787206/10000000) < -(913/10^10)
  leftSlope : ∀ w ∈ AppendixL_W40,
    (770:ℝ)/10^8 < deriv (fun x ↦ J x (2211/1000) w) (2211/1000)
  rightSlope : ∀ w ∈ AppendixR_W40,
    deriv (fun x ↦ J x (2212/1000) w) (2212/1000) < -(171:ℝ)/10^7

private theorem appendixW_pos_w50 {w : ℝ} (h : w ∈ AppendixW_W40) : w ∈ Ioo 0 1 :=
  ⟨by linarith only [h.1], by linarith only [h.2]⟩
private theorem appendixL_pos_w50 {w : ℝ} (h : w ∈ AppendixL_W40) : w ∈ Ioo 0 1 :=
  ⟨by linarith only [h.1], by linarith only [h.2]⟩
private theorem appendixR_pos_w50 {w : ℝ} (h : w ∈ AppendixR_W40) : w ∈ Ioo 0 1 :=
  ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- Exact semantic agreement between the printed claims and the technical
    certificate interface. This is not itself any of the remaining numeric bounds. -/
theorem sequential_printed_appendix_iff_w50 :
    SequentialPrintedAppendixW50 ↔ PublishedAppendixNumericalW40 := by
  constructor
  · intro h
    refine ⟨fun b hb ↦ ⟨h.weightLow b hb, h.weightHigh b hb⟩, h.zero, ?_, ?_, h.outside,
      ?_, ⟨h.leftLowerGap, h.leftUpperGap, h.rightLowerGap, h.rightUpperGap⟩, ?_, ?_⟩
    · intro b hb w hw a ha
      simpa only [(hasDerivAt_J_eval a b w (appendixW_pos_w50 hw)).deriv] using h.near b hb w hw a ha
    · intro b hb w hw a ha
      simpa only [(hasDerivAt_deriv_J_eval a b w (appendixW_pos_w50 hw)).deriv] using h.center b hb w hw a ha
    · intro b hb w hw
      rw [saddleStateError_appendix (11/2) b w (appendixW_pos_w50 hw)]
      exact h.state b hb w hw
    · intro w hw
      simpa only [(hasDerivAt_J_eval (2211/1000) (2211/1000) w (appendixL_pos_w50 hw)).deriv] using h.leftSlope w hw
    · intro w hw
      simpa only [(hasDerivAt_J_eval (2212/1000) (2212/1000) w (appendixR_pos_w50 hw)).deriv] using h.rightSlope w hw
  · intro h
    refine ⟨fun b hb ↦ (h.wide_gaps b hb).1, fun b hb ↦ (h.wide_gaps b hb).2, h.zero_risk,
      ?_, ?_, h.off_center_risk, ?_, h.narrow_gaps.1, h.narrow_gaps.2.1,
      h.narrow_gaps.2.2.1, h.narrow_gaps.2.2.2, ?_, ?_⟩
    · intro b hb w hw a ha
      rw [(hasDerivAt_J_eval a b w (appendixW_pos_w50 hw)).deriv]
      exact h.near_decrease b hb w hw a ha
    · intro b hb w hw a ha
      rw [(hasDerivAt_deriv_J_eval a b w (appendixW_pos_w50 hw)).deriv]
      exact h.central_curvature b hb w hw a ha
    · intro b hb w hw
      simpa only [saddleStateError_appendix (11/2) b w (appendixW_pos_w50 hw)] using h.high_state b hb w hw
    · intro w hw
      rw [(hasDerivAt_J_eval (2211/1000) (2211/1000) w (appendixL_pos_w50 hw)).deriv]
      exact h.narrow_left_slope w hw
    · intro w hw
      rw [(hasDerivAt_J_eval (2212/1000) (2212/1000) w (appendixR_pos_w50 hw)).deriv]
      exact h.narrow_right_slope w hw

#print axioms sequential_printed_appendix_iff_w50
end
end MathProofs.SequentialRobustLearning
