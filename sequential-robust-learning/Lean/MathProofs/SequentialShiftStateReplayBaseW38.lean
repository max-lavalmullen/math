import MathProofs.SequentialDyadicShiftQuadratureW38
namespace MathProofs.SequentialRobustLearning
open DyadicBox

theorem sumBoxes_from_exact_values_w38 {T : Type} (f : T → Option DyadicBox)
    (v : T → DyadicBox) (L : List T) (h : ∀ j, f j = some (v j)) :
    sumBoxes f L = some ((L.map v).foldr DyadicBox.add (integer 0)) := by
  induction L with
  | nil => rfl
  | cons q qs ih => simp [sumBoxes,h,ih]

theorem shifted_row_from_exact_chunks_w38 (A B W : DyadicBox) (p : ShiftTimeW38)
    (v : Fin 14 → DyadicBox)
    (h : ∀ j, shiftQuadChunkW38 A B W p j = some (v j)) :
    shiftQuadRowW38 A B W p = some
      ((ratBox (quadWeightQ 0 1 36 p)).mul
        (((List.finRange 14).map v).foldr DyadicBox.add (integer 0))) := by
  unfold shiftQuadRowW38
  rw [sumBoxes_from_exact_values_w38 _ v _ h]
  rfl

#print axioms shifted_row_from_exact_chunks_w38
end MathProofs.SequentialRobustLearning
