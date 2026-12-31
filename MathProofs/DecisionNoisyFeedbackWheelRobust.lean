import MathProofs.DecisionNoisyFeedbackWheelFinal
import MathProofs.DecisionNoisyFeedbackContinuity
namespace NoisyWheel
open Finset DecisionNoisyFeedback
noncomputable section
theorem strict_gap_open_neighborhood (R:Fin 2→Fin 2→ℝ) (RS:∀ b,∑ y,R b y=1)
    (ε:ℝ) (D:∀ b,(∑ y,|Q b y-R b y|)/2≤ε) (small:ε<9/6400) :
    SharedEdgePass (M:=Fin 2) R wheelEdge (91/100-ε) ∧
    ¬SharedFamilyPass (M:=Fin 2) R (PairFamily wheelEdge) (91/100-ε) := by
  refine ⟨edge_channel_transfer Q R Q_sum RS ε D wheelEdge _ wheel_edge_lower,?_⟩
  intro H
  rw [←wheel_family_eq] at H
  have DR:∀ b,(∑ y,|R b y-Q b y|)/2≤ε:=by
    intro b
    simp_rw [abs_sub_comm (R b _)]
    exact D b
  have A:=family_channel_transfer R Q RS Q_sum ε DR wheelFamily _ H
  have B:=wheel_incidence_upper _ A
  linarith
#print axioms strict_gap_open_neighborhood
end
end NoisyWheel
