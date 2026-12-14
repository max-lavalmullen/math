import MathProofs.SequentialLongCurvatureQuadW44
import MathProofs.SequentialFastReplayW43

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 10000
set_option maxHeartbeats 3600000

abbrev LongCurvTimeW44 := QNode 17
abbrev LongCurvObsW44 := QNode 9

def longCurvObsIndexW44 (q : LongCurvObsW44) : ℕ :=
  q.1.val*20+q.2.1.val*2+(if q.2.2 then 1 else 0)

def longCurvChooseW44 (mask : ℕ) (q : LongCurvObsW44) : Bool :=
  mask.testBit (longCurvObsIndexW44 q)

def longCurvTimeBoxW44 (p : LongCurvTimeW44) : DyadicBox := ratBox (quadNodeQ 0 1 17 p)

def longCurvCoeffW44 (B W : DyadicBox) (p : LongCurvTimeW44) : Option DyadicBox :=
  dyadicNormK_w40 memoExpOneSideW43 B W (longCurvTimeBoxW44 p)

def longCurvObsPanelW44 (j : Fin 9) : List LongCurvObsW44 :=
  [j].product ((List.finRange 10).product [false,true])

def longCurvHybridNodeW44 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : ShiftObsCachedW40) (choose : Bool) : Option DyadicBox :=
  if choose then fixedNodeFastW43 K T C else fixedOldNodeFastW43 B W T C

def longCurvHybridChunkW44 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : LongCurvObsW44 → ShiftObsCachedW40) (choose : LongCurvObsW44 → Bool) (j : Fin 9) :
    Option DyadicBox :=
  sumBoxes (fun q ↦ longCurvHybridNodeW44 B W K T (C q) (choose q)) (longCurvObsPanelW44 j)

def longCurvHybridRowW44 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : LongCurvObsW44 → ShiftObsCachedW40) (choose : LongCurvObsW44 → Bool) (p : LongCurvTimeW44) :
    Option DyadicBox :=
  (sumBoxes (longCurvHybridChunkW44 B W K T C choose) (List.finRange 9)).map
    (fun s ↦ (ratBox (quadWeightQ 0 1 17 p)).mul s)

theorem longCurvHybridRow_from_chunks_w44 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : LongCurvObsW44 → ShiftObsCachedW40) (choose : LongCurvObsW44 → Bool) (p : LongCurvTimeW44)
    (R : Fin 9 → DyadicBox) (h : ∀ j, longCurvHybridChunkW44 B W K T C choose j = some (R j)) :
    longCurvHybridRowW44 B W K T C choose p =
      (sumBoxes (fun j ↦ some (R j)) (List.finRange 9)).map
        (fun s ↦ (ratBox (quadWeightQ 0 1 17 p)).mul s) := by
  unfold longCurvHybridRowW44
  rw [show longCurvHybridChunkW44 B W K T C choose = fun j ↦ some (R j) from funext h]

theorem longCurvOld_node_eq_w44 (A B W U : DyadicBox) (q : LongCurvObsW44)
    (C : ShiftObsCachedW40) (h : shiftObsCachedAtW40 9 q = some C) :
    fixedOldNodeFastW43 B W (fixedAffineDataW43 A B U) C =
    (dyadicShiftedFixedFirstW39 fineExpW38 A B W U (ratBox (quadNodeQ 0 6 9 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 6 9 q)).mul D) := by
  obtain ⟨hz,hw,hg⟩ := shiftObsCachedAt_parts_w40 h
  rw [←hz,←hw]
  unfold fixedOldNodeFastW43 fixedAffineDataW43 dyadicShiftedFixedFirstW39
  simp only [mulFastLeft_eq_w43,memoExpOneSide_eq_w38,hg]
  cases dyadicFixedStateWeightW39 fineExpW38 B W U (C.z.add (A.mul U)) <;>
    cases dyadicFixedStateWeightW39 fineExpW38 B W U (C.z.neg.add (A.mul U)) <;> rfl

theorem longCurvFast_node_eq_w44 (A B K U : DyadicBox) (q : LongCurvObsW44)
    (C : ShiftObsCachedW40) (h : shiftObsCachedAtW40 9 q = some C) :
    fixedNodeFastW43 K (fixedAffineDataW43 A B U) C =
    (dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 6 9 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 6 9 q)).mul D) := by
  rw [fixedNodeFast_eq_w43]
  obtain ⟨hz,hw,hg⟩ := shiftObsCachedAt_parts_w40 h
  rw [←hz,←hw]
  unfold shiftFixedNodeCacheW40 dyadicShiftFixedWithK_w40
  simp only [hg]
  cases dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.add (A.mul U)) <;>
    cases dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.neg.add (A.mul U)) <;> rfl

noncomputable section
theorem longCurvHybrid_node_sound_w44 {A B W K U D : DyadicBox} {a b w u : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (hu : U.Holds u) (hk : dyadicNormK_w40 memoExpOneSideW43 B W U = some K)
    (q : LongCurvObsW44) (C : ShiftObsCachedW40)
    (hC : shiftObsCachedAtW40 9 q = some C) (choose : Bool)
    (h : longCurvHybridNodeW44 B W K (fixedAffineDataW43 A B U) C choose = some D) :
    D.Holds (compositeWeight 0 6 9 q *
      shiftedFixedStateFirstW39 a b w u (compositeNode 0 6 9 q)) := by
  have hZ : (ratBox (quadNodeQ 0 6 9 q)).Holds (compositeNode 0 6 9 q) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 9 q)
  have hW : (ratBox (quadWeightQ 0 6 9 q)).Holds (compositeWeight 0 6 9 q) := by
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 6 9 q)
  change (if choose = true then _ else _) = some D at h
  cases choose
  · simp only [Bool.false_eq_true,ite_false,longCurvOld_node_eq_w44 A B W U q C hC] at h
    cases hh : dyadicShiftedFixedFirstW39 fineExpW38 A B W U (ratBox (quadNodeQ 0 6 9 q)) with
    | none => simp [hh] at h
    | some P =>
      have E : (ratBox (quadWeightQ 0 6 9 q)).mul P = D :=
        Option.some.inj (by simpa [hh] using h)
      rw [←E]
      exact holds_mul hW (dyadicShiftedFixedFirst_sound_w39 fineExp_sound_w38 ha hb hw hu hZ hw0 hh)
  · simp only [if_true,longCurvFast_node_eq_w44 A B K U q C hC] at h
    have hk' := dyadicNormK_sound_w40 (memoExpOneSide_eq_w38 ▸ fineExp_sound_w38) hb hw hu hk
    cases hh : dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 6 9 q)) with
    | none => simp [hh] at h
    | some P =>
      have E : (ratBox (quadWeightQ 0 6 9 q)).mul P = D :=
        Option.some.inj (by simpa [hh] using h)
      rw [←E]
      exact holds_mul hW (dyadicShiftFixedWithK_sound_w40 fineExp_sound_w38 ha hb hk' hu hZ hw0 hh)

private theorem longCurvObsSum (g : LongCurvObsW44 → ℝ) :
    ((List.finRange 9).map fun j ↦ ((longCurvObsPanelW44 j).map g).sum).sum = ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange 9 = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [longCurvObsPanelW44,List.product]

theorem longCurvHybrid_row_sound_w44 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : LongCurvTimeW44) (C : LongCurvObsW44 → ShiftObsCachedW40) (choose : LongCurvObsW44 → Bool)
    (hC : ∀ q, shiftObsCachedAtW40 9 q = some (C q)) (hk : longCurvCoeffW44 B W p = some K)
    (h : longCurvHybridRowW44 B W K (fixedAffineDataW43 A B (longCurvTimeBoxW44 p)) C choose p = some D) :
    D.Holds (compositeWeight 0 1 17 p * ∑ q : LongCurvObsW44,
      compositeWeight 0 6 9 q * shiftedFixedStateFirstW39 a b w
        (compositeNode 0 1 17 p) (compositeNode 0 6 9 q)) := by
  let g (q : LongCurvObsW44) := compositeWeight 0 6 9 q *
    shiftedFixedStateFirstW39 a b w (compositeNode 0 1 17 p) (compositeNode 0 6 9 q)
  let G (j : Fin 9) := ((longCurvObsPanelW44 j).map g).sum
  let R := sumBoxes (longCurvHybridChunkW44 B W K
    (fixedAffineDataW43 A B (longCurvTimeBoxW44 p)) C choose) (List.finRange 9)
  have hu : (longCurvTimeBoxW44 p).Holds (compositeNode 0 1 17 p) := by
    simpa [longCurvTimeBoxW44,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 17 p)
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 17 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 9).map G).sum) :=
      sumBoxes_sound _ _ _ (fun j _ Y hj ↦
        sumBoxes_sound _ _ _ (fun q _ Z hz ↦
          longCurvHybrid_node_sound_w44 ha hb hw hw0 hu hk q (C q) (hC q) (choose q) hz) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 17 p)).Holds (compositeWeight 0 1 17 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 17 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 17 p)).mul X).Holds
      (compositeWeight 0 1 17 p * ((List.finRange 9).map fun j ↦ ((longCurvObsPanelW44 j).map g).sum).sum) at E
    rw [longCurvObsSum] at E
    exact E

theorem longCurvHybrid_from_rows_w44 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (C : LongCurvObsW44 → ShiftObsCachedW40) (choose : LongCurvTimeW44 → LongCurvObsW44 → Bool)
    (K R : LongCurvTimeW44 → DyadicBox)
    (hC : ∀ q, shiftObsCachedAtW40 9 q = some (C q))
    (hk : ∀ p, longCurvCoeffW44 B W p = some (K p))
    (hr : ∀ p, longCurvHybridRowW44 B W (K p)
      (fixedAffineDataW43 A B (longCurvTimeBoxW44 p)) C (choose p) p = some (R p)) :
    (∑ p : LongCurvTimeW44, (R p).lower) ≤ shiftFixedFirstQuadratureLongW44 a b w := by
  unfold shiftFixedFirstQuadratureLongW44
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦
    (longCurvHybrid_row_sound_w44 ha hb hw hw0 p C (choose p) hC (hk p) (hr p)).1

#print axioms longCurvHybrid_from_rows_w44
end
end MathProofs.SequentialRobustLearning
