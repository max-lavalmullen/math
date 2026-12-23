import MathProofs.SequentialMiddleCurvatureQuadW48
import MathProofs.SequentialFastReplayW43

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 10000
set_option maxHeartbeats 3600000

def middleObsCachedAtW48 (n : ℕ) (q : QNode n) : Option ShiftObsCachedW40 := do
  let Z := ratBox (quadNodeQ 0 4 n q)
  let G ← fastPhi fineExpW38 Z
  some ⟨Z, ratBox (quadWeightQ 0 4 n q), G⟩

def middleObsFastW48 (n : ℕ) (q : QNode n) : Option ShiftObsCachedW40 := do
  let Z := ratBox (quadNodeQ 0 4 n q)
  let G ← fastPhi memoExpOneSideW43 Z
  some ⟨Z, ratBox (quadWeightQ 0 4 n q), G⟩

theorem middleObsFast_eq_w48 (n : ℕ) (q : QNode n) :
    middleObsFastW48 n q = middleObsCachedAtW48 n q := by
  simp only [middleObsFastW48, middleObsCachedAtW48, memoExpOneSide_eq_w38]

theorem middleObsCachedAt_parts_w48 {n : ℕ} {q : QNode n} {C : ShiftObsCachedW40}
    (h : middleObsCachedAtW48 n q = some C) :
    C.z = ratBox (quadNodeQ 0 4 n q) ∧ C.weight = ratBox (quadWeightQ 0 4 n q) ∧
    fastPhi fineExpW38 C.z = some C.gaussian := by
  unfold middleObsCachedAtW48 at h
  cases hg : fastPhi fineExpW38 (ratBox (quadNodeQ 0 4 n q)) with
  | none => simp [hg] at h
  | some G =>
    have H : ⟨ratBox (quadNodeQ 0 4 n q),ratBox (quadWeightQ 0 4 n q),G⟩ = C :=
      Option.some.inj (by simpa [hg] using h)
    simp only [←H,hg,and_self]

abbrev MiddleCurvTimeW48 := QNode 11
abbrev MiddleCurvObsW48 := QNode 5

def middleCurvObsIndexW48 (q : MiddleCurvObsW48) : ℕ :=
  q.1.val*20+q.2.1.val*2+(if q.2.2 then 1 else 0)

def middleCurvChooseW48 (mask : ℕ) (q : MiddleCurvObsW48) : Bool :=
  mask.testBit (middleCurvObsIndexW48 q)

def middleCurvTimeBoxW48 (p : MiddleCurvTimeW48) : DyadicBox := ratBox (quadNodeQ 0 1 11 p)

def middleCurvCoeffW48 (B W : DyadicBox) (p : MiddleCurvTimeW48) : Option DyadicBox :=
  dyadicNormK_w40 memoExpOneSideW43 B W (middleCurvTimeBoxW48 p)

def middleCurvObsPanelW48 (j : Fin 5) : List MiddleCurvObsW48 :=
  [j].product ((List.finRange 10).product [false,true])

def middleCurvHybridNodeW48 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : ShiftObsCachedW40) (choose : Bool) : Option DyadicBox :=
  if choose then fixedNodeFastW43 K T C else fixedOldNodeFastW43 B W T C

def middleCurvHybridChunkW48 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : MiddleCurvObsW48 → ShiftObsCachedW40) (choose : MiddleCurvObsW48 → Bool) (j : Fin 5) :
    Option DyadicBox :=
  sumBoxes (fun q ↦ middleCurvHybridNodeW48 B W K T (C q) (choose q)) (middleCurvObsPanelW48 j)

def middleCurvHybridRowW48 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : MiddleCurvObsW48 → ShiftObsCachedW40) (choose : MiddleCurvObsW48 → Bool) (p : MiddleCurvTimeW48) :
    Option DyadicBox :=
  (sumBoxes (middleCurvHybridChunkW48 B W K T C choose) (List.finRange 5)).map
    (fun s ↦ (ratBox (quadWeightQ 0 1 11 p)).mul s)

theorem middleCurvHybridRow_from_chunks_w48 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : MiddleCurvObsW48 → ShiftObsCachedW40) (choose : MiddleCurvObsW48 → Bool) (p : MiddleCurvTimeW48)
    (R : Fin 5 → DyadicBox) (h : ∀ j, middleCurvHybridChunkW48 B W K T C choose j = some (R j)) :
    middleCurvHybridRowW48 B W K T C choose p =
      (sumBoxes (fun j ↦ some (R j)) (List.finRange 5)).map
        (fun s ↦ (ratBox (quadWeightQ 0 1 11 p)).mul s) := by
  unfold middleCurvHybridRowW48
  rw [show middleCurvHybridChunkW48 B W K T C choose = fun j ↦ some (R j) from funext h]

theorem middleCurvOld_node_eq_w48 (A B W U : DyadicBox) (q : MiddleCurvObsW48)
    (C : ShiftObsCachedW40) (h : middleObsCachedAtW48 5 q = some C) :
    fixedOldNodeFastW43 B W (fixedAffineDataW43 A B U) C =
    (dyadicShiftedFixedFirstW39 fineExpW38 A B W U (ratBox (quadNodeQ 0 4 5 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 4 5 q)).mul D) := by
  obtain ⟨hz,hw,hg⟩ := middleObsCachedAt_parts_w48 h
  rw [←hz,←hw]
  unfold fixedOldNodeFastW43 fixedAffineDataW43 dyadicShiftedFixedFirstW39
  simp only [mulFastLeft_eq_w43,memoExpOneSide_eq_w38,hg]
  cases dyadicFixedStateWeightW39 fineExpW38 B W U (C.z.add (A.mul U)) <;>
    cases dyadicFixedStateWeightW39 fineExpW38 B W U (C.z.neg.add (A.mul U)) <;> rfl

theorem middleCurvFast_node_eq_w48 (A B K U : DyadicBox) (q : MiddleCurvObsW48)
    (C : ShiftObsCachedW40) (h : middleObsCachedAtW48 5 q = some C) :
    fixedNodeFastW43 K (fixedAffineDataW43 A B U) C =
    (dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 4 5 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 4 5 q)).mul D) := by
  rw [fixedNodeFast_eq_w43]
  obtain ⟨hz,hw,hg⟩ := middleObsCachedAt_parts_w48 h
  rw [←hz,←hw]
  unfold shiftFixedNodeCacheW40 dyadicShiftFixedWithK_w40
  simp only [hg]
  cases dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.add (A.mul U)) <;>
    cases dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.neg.add (A.mul U)) <;> rfl

noncomputable section
theorem middleCurvHybrid_node_sound_w48 {A B W K U D : DyadicBox} {a b w u : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (hu : U.Holds u) (hk : dyadicNormK_w40 memoExpOneSideW43 B W U = some K)
    (q : MiddleCurvObsW48) (C : ShiftObsCachedW40)
    (hC : middleObsCachedAtW48 5 q = some C) (choose : Bool)
    (h : middleCurvHybridNodeW48 B W K (fixedAffineDataW43 A B U) C choose = some D) :
    D.Holds (compositeWeight 0 4 5 q *
      shiftedFixedStateFirstW39 a b w u (compositeNode 0 4 5 q)) := by
  have hZ : (ratBox (quadNodeQ 0 4 5 q)).Holds (compositeNode 0 4 5 q) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 4 5 q)
  have hW : (ratBox (quadWeightQ 0 4 5 q)).Holds (compositeWeight 0 4 5 q) := by
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 4 5 q)
  change (if choose = true then _ else _) = some D at h
  cases choose
  · simp only [Bool.false_eq_true,ite_false,middleCurvOld_node_eq_w48 A B W U q C hC] at h
    cases hh : dyadicShiftedFixedFirstW39 fineExpW38 A B W U (ratBox (quadNodeQ 0 4 5 q)) with
    | none => simp [hh] at h
    | some P =>
      have E : (ratBox (quadWeightQ 0 4 5 q)).mul P = D :=
        Option.some.inj (by simpa [hh] using h)
      rw [←E]
      exact holds_mul hW (dyadicShiftedFixedFirst_sound_w39 fineExp_sound_w38 ha hb hw hu hZ hw0 hh)
  · simp only [if_true,middleCurvFast_node_eq_w48 A B K U q C hC] at h
    have hk' := dyadicNormK_sound_w40 (memoExpOneSide_eq_w38 ▸ fineExp_sound_w38) hb hw hu hk
    cases hh : dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 4 5 q)) with
    | none => simp [hh] at h
    | some P =>
      have E : (ratBox (quadWeightQ 0 4 5 q)).mul P = D :=
        Option.some.inj (by simpa [hh] using h)
      rw [←E]
      exact holds_mul hW (dyadicShiftFixedWithK_sound_w40 fineExp_sound_w38 ha hb hk' hu hZ hw0 hh)

private theorem middleCurvObsSum (g : MiddleCurvObsW48 → ℝ) :
    ((List.finRange 5).map fun j ↦ ((middleCurvObsPanelW48 j).map g).sum).sum = ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange 5 = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [middleCurvObsPanelW48,List.product]

theorem middleCurvHybrid_row_sound_w48 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : MiddleCurvTimeW48) (C : MiddleCurvObsW48 → ShiftObsCachedW40) (choose : MiddleCurvObsW48 → Bool)
    (hC : ∀ q, middleObsCachedAtW48 5 q = some (C q)) (hk : middleCurvCoeffW48 B W p = some K)
    (h : middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p)) C choose p = some D) :
    D.Holds (compositeWeight 0 1 11 p * ∑ q : MiddleCurvObsW48,
      compositeWeight 0 4 5 q * shiftedFixedStateFirstW39 a b w
        (compositeNode 0 1 11 p) (compositeNode 0 4 5 q)) := by
  let g (q : MiddleCurvObsW48) := compositeWeight 0 4 5 q *
    shiftedFixedStateFirstW39 a b w (compositeNode 0 1 11 p) (compositeNode 0 4 5 q)
  let G (j : Fin 5) := ((middleCurvObsPanelW48 j).map g).sum
  let R := sumBoxes (middleCurvHybridChunkW48 B W K
    (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p)) C choose) (List.finRange 5)
  have hu : (middleCurvTimeBoxW48 p).Holds (compositeNode 0 1 11 p) := by
    simpa [middleCurvTimeBoxW48,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 11 p)
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 11 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 5).map G).sum) :=
      sumBoxes_sound _ _ _ (fun j _ Y hj ↦
        sumBoxes_sound _ _ _ (fun q _ Z hz ↦
          middleCurvHybrid_node_sound_w48 ha hb hw hw0 hu hk q (C q) (hC q) (choose q) hz) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 11 p)).Holds (compositeWeight 0 1 11 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 11 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 11 p)).mul X).Holds
      (compositeWeight 0 1 11 p * ((List.finRange 5).map fun j ↦ ((middleCurvObsPanelW48 j).map g).sum).sum) at E
    rw [middleCurvObsSum] at E
    exact E

theorem middleCurvHybrid_from_rows_w48 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (C : MiddleCurvObsW48 → ShiftObsCachedW40) (choose : MiddleCurvTimeW48 → MiddleCurvObsW48 → Bool)
    (K R : MiddleCurvTimeW48 → DyadicBox)
    (hC : ∀ q, middleObsCachedAtW48 5 q = some (C q))
    (hk : ∀ p, middleCurvCoeffW48 B W p = some (K p))
    (hr : ∀ p, middleCurvHybridRowW48 B W (K p)
      (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p)) C (choose p) p = some (R p)) :
    (∑ p : MiddleCurvTimeW48, (R p).lower) ≤ shiftFixedFirstQuadratureMiddleW48 a b w := by
  unfold shiftFixedFirstQuadratureMiddleW48
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦
    (middleCurvHybrid_row_sound_w48 ha hb hw hw0 p C (choose p) hC (hk p) (hr p)).1

#print axioms middleCurvHybrid_from_rows_w48
end
end MathProofs.SequentialRobustLearning
