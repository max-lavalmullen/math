import MathProofs.SequentialDyadicSharedVariableGridW35
import MathProofs.SequentialDyadicChunkedRows

/-! Exact small certificates can be composed without forcing the kernel
to normalize a whole dense interval row inside a single proof. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox

def sharedJetChunk (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (Z : ℤ) (n m j start count : ℕ) : Option DyadicBox :=
  sumBoxes (sharedVariableCell i negative eval A B W Z n m j) (List.range' start count)

theorem sharedJetChunk_append (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (Z : ℤ)
    (n m j start len₁ len₂ : ℕ) {X Y : DyadicBox}
    (hx : sharedJetChunk i negative eval A B W Z n m j start len₁ = some X)
    (hy : sharedJetChunk i negative eval A B W Z n m j (start+len₁) len₂ = some Y) :
    sharedJetChunk i negative eval A B W Z n m j start (len₁+len₂) = some (X.add Y) := by
  unfold sharedJetChunk at hx hy ⊢
  have h := sumBoxes_append_some _ hx hy
  rw [List.range'_append_1] at h
  exact h

theorem sharedJetRow_of_whole_chunk (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (Z : ℤ) (n m j : ℕ) :
    sharedJetChunk i negative eval A B W Z n m j 0 m =
      sharedVariableRow i negative eval A B W Z n m j := by
  simp [sharedJetChunk,sharedVariableRow,List.range_eq_range']

#print axioms sharedJetChunk_append
#print axioms sharedJetRow_of_whole_chunk
end MathProofs.SequentialRobustLearning
