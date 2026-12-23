import MathProofs.SequentialFixedCurvatureHybridW40
import MathProofs.SequentialObsCacheN14W40Certified
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1800000

/-- Bit choices are an untrusted proposal; only the chosen node is replayed. -/
def hybridObsIndexW41 (q : ShiftFixedObsW39) : ℕ :=
  q.1.val*20+q.2.1.val*2+(if q.2.2 then 1 else 0)

def hybridChooseW41 (bits : ℕ) (q : ShiftFixedObsW39) : Bool :=
  bits.testBit (hybridObsIndexW41 q)

def hybridRowW41 (A B W K : DyadicBox) (p : ShiftFixedTimeW39) (bits : ℕ) : Option DyadicBox :=
  (sumBoxes (shiftFixedHybridChunkW40 A B W K p ObsCacheN14W40.table (hybridChooseW41 bits))
      (List.finRange 14)).map (fun Q ↦ (ratBox (quadWeightQ 0 1 36 p)).mul Q)

theorem hybridRow_from_chunks_w41 (A B W K : DyadicBox) (p : ShiftFixedTimeW39) (bits : ℕ)
    (C : Fin 14 → DyadicBox)
    (h : ∀ j, shiftFixedHybridChunkW40 A B W K p ObsCacheN14W40.table (hybridChooseW41 bits) j = some (C j)) :
    hybridRowW41 A B W K p bits =
      (sumBoxes (fun j ↦ some (C j)) (List.finRange 14)).map (fun Q ↦ (ratBox (quadWeightQ 0 1 36 p)).mul Q) := by
  have H : shiftFixedHybridChunkW40 A B W K p ObsCacheN14W40.table (hybridChooseW41 bits) =
      fun j ↦ some (C j) := funext h
  rw [hybridRowW41,H]

noncomputable section
theorem hybridLower_from_rows_w41 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (K R : ShiftFixedTimeW39 → DyadicBox) (mask : ShiftFixedTimeW39 → ℕ)
    (hk : ∀ p, shiftFixedFastKAtW40 B W p = some (K p))
    (hR : ∀ p, hybridRowW41 A B W (K p) p (mask p) = some (R p)) :
    (∑ p : ShiftFixedTimeW39, (R p).lower) ≤ shiftFixedFirstQuadratureW39 a b w :=
  shift_fixed_hybrid_lower_from_rows_w40 ha hb hw hw0 ObsCacheN14W40.table
    (fun p ↦ hybridChooseW41 (mask p)) K R ObsCacheN14W40.all_cached hk hR

#print axioms hybridRow_from_chunks_w41
#print axioms hybridLower_from_rows_w41
end
end MathProofs.SequentialRobustLearning
