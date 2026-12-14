import MathProofs.SequentialDyadicVariableFactoredGrid
import MathProofs.SequentialDyadicChunkedRows

/-! Exact small certificates can be composed without forcing the kernel
to normalize a whole dense interval row inside a single proof. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox

def variableJetChunk (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (Z : ℤ) (n m j start count : ℕ) : Option DyadicBox :=
  sumBoxes (variableFactoredCell i negative eval A B W Z n m j) (List.range' start count)

theorem variableJetChunk_append (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (Z : ℤ)
    (n m j start len₁ len₂ : ℕ) {X Y : DyadicBox}
    (hx : variableJetChunk i negative eval A B W Z n m j start len₁ = some X)
    (hy : variableJetChunk i negative eval A B W Z n m j (start+len₁) len₂ = some Y) :
    variableJetChunk i negative eval A B W Z n m j start (len₁+len₂) = some (X.add Y) := by
  unfold variableJetChunk at hx hy ⊢
  have h := sumBoxes_append_some _ hx hy
  rw [List.range'_append_1] at h
  exact h

theorem variableJetRow_of_whole_chunk (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (Z : ℤ) (n m j : ℕ) :
    variableJetChunk i negative eval A B W Z n m j 0 m =
      variableFactoredRow i negative eval A B W Z n m j := by
  simp [variableJetChunk,variableFactoredRow,List.range_eq_range']

#print axioms variableJetChunk_append
#print axioms variableJetRow_of_whole_chunk
end MathProofs.SequentialRobustLearning
