import MathProofs.SequentialDyadicFactoredShapeGrid

/-! Kernel replay can be checkpointed at small contiguous subrows. -/
namespace MathProofs.SequentialRobustLearning
open DyadicBox

private theorem zero_add_box (x : DyadicBox) : (integer 0).add x = x := by
  cases x
  simp [integer,point,add]

private theorem box_add_assoc (x y z : DyadicBox) : (x.add y).add z = x.add (y.add z) := by
  cases x; cases y; cases z
  simp [add,add_assoc]

theorem sumBoxes_append_some {T : Type} (f : T → Option DyadicBox)
    {xs ys : List T} {X Y : DyadicBox}
    (hx : sumBoxes f xs = some X) (hy : sumBoxes f ys = some Y) :
    sumBoxes f (xs++ys) = some (X.add Y) := by
  induction xs generalizing X with
  | nil =>
    have hX : integer 0 = X := Option.some.inj hx
    rw [←hX,zero_add_box]
    exact hy
  | cons a xs ih =>
    cases ha : f a with
    | none => simp [sumBoxes,ha] at hx
    | some A =>
      cases hx' : sumBoxes f xs with
      | none => simp [sumBoxes,ha,hx'] at hx
      | some R =>
        have hX : A.add R = X := by simpa [sumBoxes,ha,hx'] using hx
        rw [←hX,box_add_assoc]
        simp [sumBoxes,ha,ih hx']

def jetChunk (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (n m j start count : ℕ) : Option DyadicBox :=
  sumBoxes (factoredJetCell i negative eval A B W n m j) (List.range' start count)

theorem jetChunk_append (i : Fin 3) (negative : Bool) (eval : DyadicBox → Option DyadicBox)
    (A B W : DyadicBox) (n m j start len₁ len₂ : ℕ) {X Y : DyadicBox}
    (hx : jetChunk i negative eval A B W n m j start len₁ = some X)
    (hy : jetChunk i negative eval A B W n m j (start+len₁) len₂ = some Y) :
    jetChunk i negative eval A B W n m j start (len₁+len₂) = some (X.add Y) := by
  unfold jetChunk at hx hy ⊢
  have h := sumBoxes_append_some _ hx hy
  rw [List.range'_append_1] at h
  simpa using h

theorem jetRow_of_whole_chunk (i : Fin 3) (negative : Bool)
    (eval : DyadicBox → Option DyadicBox) (A B W : DyadicBox) (n m j : ℕ) :
    jetChunk i negative eval A B W n m j 0 m = factoredJetRow i negative eval A B W n m j := by
  simp [jetChunk,factoredJetRow,List.range_eq_range']

#print axioms jetChunk_append
#print axioms jetRow_of_whole_chunk
end MathProofs.SequentialRobustLearning
