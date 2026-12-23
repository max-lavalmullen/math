import MathProofs.SequentialDyadicShiftFixedFastW40
import MathProofs.SequentialDyadicFixedStateRuleW39

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1600000

def shiftFixedBoxTimeW40 (p : ShiftFixedTimeW39) : DyadicBox :=
  ratBox (quadNodeQ 0 1 36 p)

def shiftFixedFastKAtW40 (B W : DyadicBox) (p : ShiftFixedTimeW39) : Option DyadicBox :=
  dyadicNormK_w40 fineExpW38 B W (shiftFixedBoxTimeW40 p)

def shiftFixedFastNodeW40 (A B K U : DyadicBox) (q : ShiftFixedObsW39) : Option DyadicBox :=
  (dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 6 14 q))).map
    (fun D ↦ (ratBox (quadWeightQ 0 6 14 q)).mul D)

def shiftFixedFastChunkW40 (A B K U : DyadicBox) (j : Fin 14) : Option DyadicBox :=
  sumBoxes (shiftFixedFastNodeW40 A B K U) (shiftFixedObsPanelW39 j)

def shiftFixedFastRowW40 (A B W : DyadicBox) (p : ShiftFixedTimeW39) : Option DyadicBox := do
  let K ← shiftFixedFastKAtW40 B W p
  let D ← sumBoxes (shiftFixedFastChunkW40 A B K (shiftFixedBoxTimeW40 p)) (List.finRange 14)
  some ((ratBox (quadWeightQ 0 1 36 p)).mul D)

theorem shiftFixedFastRow_from_K_chunks_w40 (A B W K : DyadicBox) (p : ShiftFixedTimeW39)
    (C : Fin 14 → DyadicBox) (hk : shiftFixedFastKAtW40 B W p = some K)
    (h : ∀ j, shiftFixedFastChunkW40 A B K (shiftFixedBoxTimeW40 p) j = some (C j)) :
    shiftFixedFastRowW40 A B W p =
      (sumBoxes (fun j ↦ some (C j)) (List.finRange 14)).map
        (fun D ↦ (ratBox (quadWeightQ 0 1 36 p)).mul D) := by
  have H : shiftFixedFastChunkW40 A B K (shiftFixedBoxTimeW40 p) = fun j ↦ some (C j) := funext h
  rw [shiftFixedFastRowW40,hk]
  change (sumBoxes (shiftFixedFastChunkW40 A B K (shiftFixedBoxTimeW40 p)) (List.finRange 14) >>= _) = _
  rw [H]
  cases sumBoxes (fun j ↦ some (C j)) (List.finRange 14) <;> rfl

noncomputable section
theorem shift_fixed_fast_node_sound_w40 {A B K U : DyadicBox} {a b w u : ℝ}
    (ha : A.Holds a) (hb : B.Holds b)
    (hK : K.Holds (2*((1-w)/w)*Real.exp (b^2*u^2/2)))
    (hU : U.Holds u) (hw0 : w ∈ Ioo 0 1)
    (q : ShiftFixedObsW39) {D : DyadicBox}
    (h : shiftFixedFastNodeW40 A B K U q = some D) :
    D.Holds (compositeWeight 0 6 14 q *
      shiftedFixedStateFirstW39 a b w u (compositeNode 0 6 14 q)) := by
  let z := compositeNode 0 6 14 q
  have hZ : (ratBox (quadNodeQ 0 6 14 q)).Holds z := by
    simpa [z,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 14 q)
  let R := dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 6 14 q))
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 6 14 q)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    rw [←hD]
    have hW : (ratBox (quadWeightQ 0 6 14 q)).Holds (compositeWeight 0 6 14 q) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 6 14 q)
    exact holds_mul hW (dyadicShiftFixedWithK_sound_w40 fineExp_sound_w38 ha hb hK hU hZ hw0 hr)

private theorem shift_fast_obs_sum_w40 (g : ShiftFixedObsW39 → ℝ) :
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

theorem shift_fixed_fast_row_sound_w40 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftFixedTimeW39) {D : DyadicBox} (h : shiftFixedFastRowW40 A B W p = some D) :
    D.Holds (compositeWeight 0 1 36 p * ∑ q : ShiftFixedObsW39,
      compositeWeight 0 6 14 q * shiftedFixedStateFirstW39 a b w
        (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)) := by
  let u := compositeNode 0 1 36 p
  let U := shiftFixedBoxTimeW40 p
  let g (q : ShiftFixedObsW39) := compositeWeight 0 6 14 q *
    shiftedFixedStateFirstW39 a b w u (compositeNode 0 6 14 q)
  let G (j : Fin 14) := ((shiftFixedObsPanelW39 j).map g).sum
  have hU : U.Holds u := by
    simpa [U,u,shiftFixedBoxTimeW40,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 36 p)
  unfold shiftFixedFastRowW40 at h
  cases hk : shiftFixedFastKAtW40 B W p with
  | none => simp [hk] at h
  | some K =>
    let R := sumBoxes (shiftFixedFastChunkW40 A B K U) (List.finRange 14)
    have hK := dyadicNormK_sound_w40 fineExp_sound_w38 hb hw hU hk
    simp only [hk,Option.bind_some] at h
    change (R >>= _) = some D at h
    cases hr : R with
    | none => simp [hr] at h
    | some X =>
      have hD : (ratBox (quadWeightQ 0 1 36 p)).mul X = D :=
        Option.some.inj (by simpa [hr] using h)
      have hX : X.Holds (((List.finRange 14).map G).sum) := by
        exact sumBoxes_sound _ _ _ (fun j _ Y hj ↦
          sumBoxes_sound _ _ _ (fun q _ C hq ↦ shift_fixed_fast_node_sound_w40 ha hb hK hU hw0 q hq) hj) hr
      have hW : (ratBox (quadWeightQ 0 1 36 p)).Holds (compositeWeight 0 1 36 p) := by
        simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 36 p)
      rw [←hD]
      have E := holds_mul hW hX
      change ((ratBox (quadWeightQ 0 1 36 p)).mul X).Holds
        (compositeWeight 0 1 36 p * ((List.finRange 14).map fun j ↦ ((shiftFixedObsPanelW39 j).map g).sum).sum) at E
      rw [shift_fast_obs_sum_w40] at E
      exact E

theorem shiftFixedFast_lower_from_rows_w40 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (R : ShiftFixedTimeW39 → DyadicBox)
    (hR : ∀ p, shiftFixedFastRowW40 A B W p = some (R p)) :
    (∑ p : ShiftFixedTimeW39, (R p).lower) ≤ shiftFixedFirstQuadratureW39 a b w := by
  unfold shiftFixedFirstQuadratureW39
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦ (shift_fixed_fast_row_sound_w40 ha hb hw hw0 p (hR p)).1

#print axioms shiftFixedFastRow_from_K_chunks_w40
#print axioms shiftFixedFast_lower_from_rows_w40
end
end MathProofs.SequentialRobustLearning
