import MathProofs.SequentialDyadicCoarseMaterialized

/-! Row-wise kernel checking of materialized arithmetic tables.
A checked list supplies every finite index, not merely a tested sample. -/
namespace MathProofs.SequentialRobustLearning

def finiteRowCheck {α : Type} [DecidableEq α] {n : ℕ}
    (f g : Fin n → α) : Bool :=
  (List.finRange n).all fun i ↦ decide (f i = g i)

theorem finiteRowCheck_sound {α : Type} [DecidableEq α] {n : ℕ}
    {f g : Fin n → α} (h : finiteRowCheck f g = true) :
    ∀ i, f i = g i := by
  intro i
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem finiteRows_sound {α : Type} [DecidableEq α] {n m : ℕ}
    {f g : Fin n → Fin m → α}
    (h : ∀ j, finiteRowCheck (f j) (g j) = true) : ∀ j k, f j k = g j k :=
  fun j k ↦ finiteRowCheck_sound (h j) k

theorem offsetRows_sound {α : Type} [DecidableEq α] {n : ℕ}
    {f g : Fin n → PanelOffset → α}
    (h : ∀ j, finiteRowCheck (fun k ↦ f j (offsetDecode k))
      (fun k ↦ g j (offsetDecode k)) = true) : ∀ j k, f j k = g j k := by
  intro j k
  simpa only [offsetDecode_encode] using finiteRowCheck_sound (h j) (offsetEncode k)

theorem offsetPairRows_sound {α : Type} [DecidableEq α]
    {f g : PanelOffset → PanelOffset → α}
    (h : ∀ j, finiteRowCheck (fun k ↦ f (offsetDecode j) (offsetDecode k))
      (fun k ↦ g (offsetDecode j) (offsetDecode k)) = true) : ∀ j k, f j k = g j k := by
  intro j k
  simpa only [offsetDecode_encode] using finiteRowCheck_sound (h (offsetEncode j)) (offsetEncode k)

#print axioms finiteRowCheck_sound
#print axioms offsetRows_sound
#print axioms offsetPairRows_sound
end MathProofs.SequentialRobustLearning
