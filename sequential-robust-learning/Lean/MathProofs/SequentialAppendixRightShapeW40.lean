import MathProofs.SequentialAppendixOriginalScopeW40
import MathProofs.SequentialBernFallSegA2700B2800PanelCover
import MathProofs.SequentialBernFallSegA2800B3000PanelCover
import MathProofs.SequentialBernFallSegA3000B3200PanelCover
import MathProofs.SequentialBernFallSegA3200B3300PanelCover
import MathProofs.SequentialBernFallSegA3300B3400Joined

open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem appendix_right_shape_w40 :
    ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, ∀ a ∈ Ioo (27/10:ℝ) (17/5),
      integratedSaddleJet 1 a b w < 0 := by
  intro b hb w hw a ha
  rcases le_total a (14/5) with h|h
  · exact BernFallSegA2700B2800PanelCover.jet_certified
      ⟨by linarith only [ha.1],by linarith only [h]⟩ hb hw
  rcases le_total a 3 with h'|h'
  · exact BernFallSegA2800B3000PanelCover.jet_certified
      ⟨by linarith only [h],by linarith only [h']⟩ hb hw
  rcases le_total a (16/5) with h''|h''
  · exact BernFallSegA3000B3200PanelCover.jet_certified
      ⟨by linarith only [h'],by linarith only [h'']⟩ hb hw
  rcases le_total a (33/10) with h'''|h'''
  · exact BernFallSegA3200B3300PanelCover.jet_certified
      ⟨by linarith only [h''],by linarith only [h''']⟩ hb hw
  · exact BernFallSegA3300B3400Joined.jet_certified
      ⟨by linarith only [h'''],by linarith only [ha.2]⟩ hb hw

theorem appendix_original_scope_of_four_numeric_blocks_w40
    (hC : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, ∀ a ∈ Icc (9/5:ℝ) (27/10),
      integratedSaddleJet 2 a b w < -(527:ℝ)/10^5)
    (hL : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40, J (1800/1000) b w < (27689:ℝ)/10^6)
    (hR : ∀ b ∈ AppendixB_W40, J (2700/1000) b (47865/100000) < (27689:ℝ)/10^6)
    (hState : ∀ b ∈ AppendixB_W40, ∀ w ∈ AppendixW_W40,
      saddleStateError (11/2) b w < (246681:ℝ)/10^7) :
    PublishedAppendixNumericalW40 :=
  appendix_original_scope_of_remaining_rows_w40 hC hL hR appendix_right_shape_w40 hState

#print axioms appendix_original_scope_of_four_numeric_blocks_w40
end
end MathProofs.SequentialRobustLearning
