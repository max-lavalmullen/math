import MathProofs.SequentialDyadicBernSegmentW36
import MathProofs.SequentialDyadicChunkedRows

/-! Exact small certificates can be composed without forcing the kernel
to normalize a whole dense interval row inside a single proof. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox

def bernJetChunk (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (L Z : ℤ) (n m j start count : ℕ) : Option DyadicBox :=
  sumBoxes (bernSegmentCell i negative eval A B W L Z n m j) (List.range' start count)

theorem bernJetChunk_append (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (L Z : ℤ)
    (n m j start len₁ len₂ : ℕ) {X Y : DyadicBox}
    (hx : bernJetChunk i negative eval A B W L Z n m j start len₁ = some X)
    (hy : bernJetChunk i negative eval A B W L Z n m j (start+len₁) len₂ = some Y) :
    bernJetChunk i negative eval A B W L Z n m j start (len₁+len₂) = some (X.add Y) := by
  unfold bernJetChunk at hx hy ⊢
  have h := sumBoxes_append_some _ hx hy
  rw [List.range'_append_1] at h
  exact h

theorem bernJetRow_of_whole_chunk (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (L Z : ℤ) (n m j : ℕ) :
    bernJetChunk i negative eval A B W L Z n m j 0 m =
      bernSegmentRow i negative eval A B W L Z n m j := by
  simp [bernJetChunk,bernSegmentRow,List.range_eq_range']

#print axioms bernJetChunk_append
#print axioms bernJetRow_of_whole_chunk
end MathProofs.SequentialRobustLearning
