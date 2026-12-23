import MathProofs.SequentialDyadicShiftedSegmentW35
import MathProofs.SequentialDyadicChunkedRows

/-! Exact small certificates can be composed without forcing the kernel
to normalize a whole dense interval row inside a single proof. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox

def segmentJetChunk (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (L Z : ℤ) (n m j start count : ℕ) : Option DyadicBox :=
  sumBoxes (segmentSharedCell i negative eval A B W L Z n m j) (List.range' start count)

theorem segmentJetChunk_append (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (L Z : ℤ)
    (n m j start len₁ len₂ : ℕ) {X Y : DyadicBox}
    (hx : segmentJetChunk i negative eval A B W L Z n m j start len₁ = some X)
    (hy : segmentJetChunk i negative eval A B W L Z n m j (start+len₁) len₂ = some Y) :
    segmentJetChunk i negative eval A B W L Z n m j start (len₁+len₂) = some (X.add Y) := by
  unfold segmentJetChunk at hx hy ⊢
  have h := sumBoxes_append_some _ hx hy
  rw [List.range'_append_1] at h
  exact h

theorem segmentJetRow_of_whole_chunk (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (L Z : ℤ) (n m j : ℕ) :
    segmentJetChunk i negative eval A B W L Z n m j 0 m =
      segmentSharedRow i negative eval A B W L Z n m j := by
  simp [segmentJetChunk,segmentSharedRow,List.range_eq_range']

#print axioms segmentJetChunk_append
#print axioms segmentJetRow_of_whole_chunk
end MathProofs.SequentialRobustLearning
