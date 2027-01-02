import MathProofs.DecisionDispatchPersuasionOperational
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq J]
/-- The labelled construction really defines disjoint selected signals
and a nonnegative unselected remainder at every state. -/
theorem persuasion_selected_partition (s:ℕ) (label:I→Option J) (v:SignedCenter s⊕I):
    (∀ j,0≤persuasionSelected s label j v) ∧
    (∑ j,persuasionSelected s label j v)≤1:=by
  cases v with
  | inl i => simp [persuasionSelected]
  | inr i =>
    cases h:label i with
    | none => simp [persuasionSelected,h]
    | some j =>
      constructor
      · intro k;unfold persuasionSelected;simp only [Sum.elim_inr,h,Option.some.injEq];split <;> norm_num
      · simp [persuasionSelected,h]

theorem persuasion_row_partition (s n:ℕ) (a:ℕ→SignedCenter s→ℝ) (w:I→ℝ)
    (label:I→Option J) (v:(SignedCenter s⊕I)×Equiv.Perm (Fin n))
    (mn:0≤biasedOrbitMass (biasedSignedWeights s a w n) v):
    (∀ j,0≤persuasionRow s a w label n j v) ∧
    (∑ j,persuasionRow s a w label n j v)≤biasedOrbitMass (biasedSignedWeights s a w n) v:=by
  obtain ⟨N,S⟩:=persuasion_selected_partition s label v.1
  constructor
  · intro j;unfold persuasionRow;exact mul_nonneg mn (N j)
  · simp only [persuasionRow,←mul_sum]
    exact (mul_le_mul_of_nonneg_left S mn).trans_eq (mul_one _)
#print axioms persuasion_selected_partition
#print axioms persuasion_row_partition
end
end DecisionDispatch
