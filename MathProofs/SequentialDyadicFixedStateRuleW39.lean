import MathProofs.SequentialDyadicFixedStateCurvatureW39
import MathProofs.SequentialFixedStateCurvatureQuadW39

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1500000

abbrev ShiftFixedTimeW39 := QNode 36
abbrev ShiftFixedObsW39 := QNode 14

def shiftFixedNodeW39 (A B W : DyadicBox) (p : ShiftFixedTimeW39) (q : ShiftFixedObsW39) :
    Option DyadicBox :=
  (dyadicShiftedFixedFirstW39 fineExpW38 A B W (ratBox (quadNodeQ 0 1 36 p))
    (ratBox (quadNodeQ 0 6 14 q))).map (fun D ↦ (ratBox (quadWeightQ 0 6 14 q)).mul D)

def shiftFixedObsPanelW39 (j : Fin 14) : List ShiftFixedObsW39 :=
  [j].product ((List.finRange 10).product [false,true])

def shiftFixedChunkW39 (A B W : DyadicBox) (p : ShiftFixedTimeW39) (j : Fin 14) :
    Option DyadicBox :=
  sumBoxes (shiftFixedNodeW39 A B W p) (shiftFixedObsPanelW39 j)

def shiftFixedRowW39 (A B W : DyadicBox) (p : ShiftFixedTimeW39) : Option DyadicBox :=
  (sumBoxes (shiftFixedChunkW39 A B W p) (List.finRange 14)).map
    (fun D ↦ (ratBox (quadWeightQ 0 1 36 p)).mul D)

noncomputable section

theorem shift_fixed_node_sound_w39 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftFixedTimeW39) (q : ShiftFixedObsW39) {D : DyadicBox}
    (h : shiftFixedNodeW39 A B W p q = some D) :
    D.Holds (compositeWeight 0 6 14 q *
      shiftedFixedStateFirstW39 a b w (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)) := by
  let u := compositeNode 0 1 36 p
  let z := compositeNode 0 6 14 q
  have hU : (ratBox (quadNodeQ 0 1 36 p)).Holds u := by
    simpa [u,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 36 p)
  have hZ : (ratBox (quadNodeQ 0 6 14 q)).Holds z := by
    simpa [z,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 14 q)
  let R := dyadicShiftedFixedFirstW39 fineExpW38 A B W (ratBox (quadNodeQ 0 1 36 p))
    (ratBox (quadNodeQ 0 6 14 q))
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 6 14 q)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    rw [←hD]
    have hW : (ratBox (quadWeightQ 0 6 14 q)).Holds (compositeWeight 0 6 14 q) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 6 14 q)
    exact holds_mul hW (dyadicShiftedFixedFirst_sound_w39 fineExp_sound_w38 ha hb hw hU hZ hw0 hr)

private theorem shift_fixed_obs_sum_w39 (g : ShiftFixedObsW39 → ℝ) :
    ((List.finRange 14).map fun j ↦ ((shiftFixedObsPanelW39 j).map g).sum).sum =
      ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange 14 = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [shiftFixedObsPanelW39,List.product]

theorem shift_fixed_row_sound_w39 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftFixedTimeW39) {D : DyadicBox} (h : shiftFixedRowW39 A B W p = some D) :
    D.Holds (compositeWeight 0 1 36 p * ∑ q : ShiftFixedObsW39,
      compositeWeight 0 6 14 q * shiftedFixedStateFirstW39 a b w
        (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)) := by
  let g (q : ShiftFixedObsW39) := compositeWeight 0 6 14 q *
    shiftedFixedStateFirstW39 a b w (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)
  let G (j : Fin 14) := ((shiftFixedObsPanelW39 j).map g).sum
  let R := sumBoxes (shiftFixedChunkW39 A B W p) (List.finRange 14)
  unfold shiftFixedRowW39 at h
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 36 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 14).map G).sum) := by
      exact sumBoxes_sound _ _ _ (fun j _ B hj ↦
        sumBoxes_sound _ _ _ (fun q _ C hq ↦ shift_fixed_node_sound_w39 ha hb hw hw0 p q hq) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 36 p)).Holds (compositeWeight 0 1 36 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 36 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 36 p)).mul X).Holds
      (compositeWeight 0 1 36 p * ((List.finRange 14).map fun j ↦ ((shiftFixedObsPanelW39 j).map g).sum).sum) at E
    rw [shift_fixed_obs_sum_w39] at E
    exact E

theorem shiftFixed_lower_from_rows_w39 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (R : ShiftFixedTimeW39 → DyadicBox)
    (hR : ∀ p, shiftFixedRowW39 A B W p = some (R p)) :
    (∑ p : ShiftFixedTimeW39, (R p).lower) ≤ shiftFixedFirstQuadratureW39 a b w := by
  unfold shiftFixedFirstQuadratureW39
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦ (shift_fixed_row_sound_w39 ha hb hw hw0 p (hR p)).1

#print axioms shiftFixed_lower_from_rows_w39
end
end MathProofs.SequentialRobustLearning
