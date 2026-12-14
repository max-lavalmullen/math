import MathProofs.SequentialTightCurvatureQuadW43
import MathProofs.SequentialFastReplayW43

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 10000
set_option maxHeartbeats 3600000

abbrev SmallTimeW43 := QNode 24
abbrev SmallObsW43 := QNode 12

def smallObsIndexW43 (q : SmallObsW43) : ℕ :=
  q.1.val*20+q.2.1.val*2+(if q.2.2 then 1 else 0)

def smallChooseW43 (mask : ℕ) (q : SmallObsW43) : Bool :=
  mask.testBit (smallObsIndexW43 q)

def smallTimeBoxW43 (p : SmallTimeW43) : DyadicBox := ratBox (quadNodeQ 0 1 24 p)

def smallCoeffW43 (B W : DyadicBox) (p : SmallTimeW43) : Option DyadicBox :=
  dyadicNormK_w40 memoExpOneSideW43 B W (smallTimeBoxW43 p)

def smallObsPanelW43 (j : Fin 12) : List SmallObsW43 :=
  [j].product ((List.finRange 10).product [false,true])

def smallHybridNodeW43 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : ShiftObsCachedW40) (choose : Bool) : Option DyadicBox :=
  if choose then fixedNodeFastW43 K T C else fixedOldNodeFastW43 B W T C

def smallHybridChunkW43 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : SmallObsW43 → ShiftObsCachedW40) (choose : SmallObsW43 → Bool) (j : Fin 12) :
    Option DyadicBox :=
  sumBoxes (fun q ↦ smallHybridNodeW43 B W K T (C q) (choose q)) (smallObsPanelW43 j)

def smallHybridRowW43 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : SmallObsW43 → ShiftObsCachedW40) (choose : SmallObsW43 → Bool) (p : SmallTimeW43) :
    Option DyadicBox :=
  (sumBoxes (smallHybridChunkW43 B W K T C choose) (List.finRange 12)).map
    (fun s ↦ (ratBox (quadWeightQ 0 1 24 p)).mul s)

theorem smallHybridRow_from_chunks_w43 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : SmallObsW43 → ShiftObsCachedW40) (choose : SmallObsW43 → Bool) (p : SmallTimeW43)
    (R : Fin 12 → DyadicBox) (h : ∀ j, smallHybridChunkW43 B W K T C choose j = some (R j)) :
    smallHybridRowW43 B W K T C choose p =
      (sumBoxes (fun j ↦ some (R j)) (List.finRange 12)).map
        (fun s ↦ (ratBox (quadWeightQ 0 1 24 p)).mul s) := by
  unfold smallHybridRowW43
  rw [show smallHybridChunkW43 B W K T C choose = fun j ↦ some (R j) from funext h]

theorem smallOld_node_eq_w43 (A B W U : DyadicBox) (q : SmallObsW43)
    (C : ShiftObsCachedW40) (h : shiftObsCachedAtW40 12 q = some C) :
    fixedOldNodeFastW43 B W (fixedAffineDataW43 A B U) C =
    (dyadicShiftedFixedFirstW39 fineExpW38 A B W U (ratBox (quadNodeQ 0 6 12 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 6 12 q)).mul D) := by
  obtain ⟨hz,hw,hg⟩ := shiftObsCachedAt_parts_w40 h
  rw [←hz,←hw]
  unfold fixedOldNodeFastW43 fixedAffineDataW43 dyadicShiftedFixedFirstW39
  simp only [mulFastLeft_eq_w43,memoExpOneSide_eq_w38,hg]
  cases dyadicFixedStateWeightW39 fineExpW38 B W U (C.z.add (A.mul U)) <;>
    cases dyadicFixedStateWeightW39 fineExpW38 B W U (C.z.neg.add (A.mul U)) <;> rfl

theorem smallFast_node_eq_w43 (A B K U : DyadicBox) (q : SmallObsW43)
    (C : ShiftObsCachedW40) (h : shiftObsCachedAtW40 12 q = some C) :
    fixedNodeFastW43 K (fixedAffineDataW43 A B U) C =
    (dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 6 12 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 6 12 q)).mul D) := by
  rw [fixedNodeFast_eq_w43]
  obtain ⟨hz,hw,hg⟩ := shiftObsCachedAt_parts_w40 h
  rw [←hz,←hw]
  unfold shiftFixedNodeCacheW40 dyadicShiftFixedWithK_w40
  simp only [hg]
  cases dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.add (A.mul U)) <;>
    cases dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.neg.add (A.mul U)) <;> rfl

noncomputable section
theorem smallHybrid_node_sound_w43 {A B W K U D : DyadicBox} {a b w u : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (hu : U.Holds u) (hk : dyadicNormK_w40 memoExpOneSideW43 B W U = some K)
    (q : SmallObsW43) (C : ShiftObsCachedW40)
    (hC : shiftObsCachedAtW40 12 q = some C) (choose : Bool)
    (h : smallHybridNodeW43 B W K (fixedAffineDataW43 A B U) C choose = some D) :
    D.Holds (compositeWeight 0 6 12 q *
      shiftedFixedStateFirstW39 a b w u (compositeNode 0 6 12 q)) := by
  have hZ : (ratBox (quadNodeQ 0 6 12 q)).Holds (compositeNode 0 6 12 q) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 12 q)
  have hW : (ratBox (quadWeightQ 0 6 12 q)).Holds (compositeWeight 0 6 12 q) := by
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 6 12 q)
  change (if choose = true then _ else _) = some D at h
  cases choose
  · simp only [Bool.false_eq_true,ite_false,smallOld_node_eq_w43 A B W U q C hC] at h
    cases hh : dyadicShiftedFixedFirstW39 fineExpW38 A B W U (ratBox (quadNodeQ 0 6 12 q)) with
    | none => simp [hh] at h
    | some P =>
      have E : (ratBox (quadWeightQ 0 6 12 q)).mul P = D :=
        Option.some.inj (by simpa [hh] using h)
      rw [←E]
      exact holds_mul hW (dyadicShiftedFixedFirst_sound_w39 fineExp_sound_w38 ha hb hw hu hZ hw0 hh)
  · simp only [if_true,smallFast_node_eq_w43 A B K U q C hC] at h
    have hk' := dyadicNormK_sound_w40 (memoExpOneSide_eq_w38 ▸ fineExp_sound_w38) hb hw hu hk
    cases hh : dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 6 12 q)) with
    | none => simp [hh] at h
    | some P =>
      have E : (ratBox (quadWeightQ 0 6 12 q)).mul P = D :=
        Option.some.inj (by simpa [hh] using h)
      rw [←E]
      exact holds_mul hW (dyadicShiftFixedWithK_sound_w40 fineExp_sound_w38 ha hb hk' hu hZ hw0 hh)

private theorem smallObsSum (g : SmallObsW43 → ℝ) :
    ((List.finRange 12).map fun j ↦ ((smallObsPanelW43 j).map g).sum).sum = ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange 12 = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [smallObsPanelW43,List.product]

theorem smallHybrid_row_sound_w43 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : SmallTimeW43) (C : SmallObsW43 → ShiftObsCachedW40) (choose : SmallObsW43 → Bool)
    (hC : ∀ q, shiftObsCachedAtW40 12 q = some (C q)) (hk : smallCoeffW43 B W p = some K)
    (h : smallHybridRowW43 B W K (fixedAffineDataW43 A B (smallTimeBoxW43 p)) C choose p = some D) :
    D.Holds (compositeWeight 0 1 24 p * ∑ q : SmallObsW43,
      compositeWeight 0 6 12 q * shiftedFixedStateFirstW39 a b w
        (compositeNode 0 1 24 p) (compositeNode 0 6 12 q)) := by
  let g (q : SmallObsW43) := compositeWeight 0 6 12 q *
    shiftedFixedStateFirstW39 a b w (compositeNode 0 1 24 p) (compositeNode 0 6 12 q)
  let G (j : Fin 12) := ((smallObsPanelW43 j).map g).sum
  let R := sumBoxes (smallHybridChunkW43 B W K
    (fixedAffineDataW43 A B (smallTimeBoxW43 p)) C choose) (List.finRange 12)
  have hu : (smallTimeBoxW43 p).Holds (compositeNode 0 1 24 p) := by
    simpa [smallTimeBoxW43,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 24 p)
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 24 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 12).map G).sum) :=
      sumBoxes_sound _ _ _ (fun j _ Y hj ↦
        sumBoxes_sound _ _ _ (fun q _ Z hz ↦
          smallHybrid_node_sound_w43 ha hb hw hw0 hu hk q (C q) (hC q) (choose q) hz) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 24 p)).Holds (compositeWeight 0 1 24 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 24 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 24 p)).mul X).Holds
      (compositeWeight 0 1 24 p * ((List.finRange 12).map fun j ↦ ((smallObsPanelW43 j).map g).sum).sum) at E
    rw [smallObsSum] at E
    exact E

theorem smallHybrid_from_rows_w43 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (C : SmallObsW43 → ShiftObsCachedW40) (choose : SmallTimeW43 → SmallObsW43 → Bool)
    (K R : SmallTimeW43 → DyadicBox)
    (hC : ∀ q, shiftObsCachedAtW40 12 q = some (C q))
    (hk : ∀ p, smallCoeffW43 B W p = some (K p))
    (hr : ∀ p, smallHybridRowW43 B W (K p)
      (fixedAffineDataW43 A B (smallTimeBoxW43 p)) C (choose p) p = some (R p)) :
    (∑ p : SmallTimeW43, (R p).lower) ≤ shiftFixedFirstQuadratureSmallW43 a b w := by
  unfold shiftFixedFirstQuadratureSmallW43
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦
    (smallHybrid_row_sound_w43 ha hb hw hw0 p C (choose p) hC (hk p) (hr p)).1

#print axioms smallHybrid_from_rows_w43
end
end MathProofs.SequentialRobustLearning
