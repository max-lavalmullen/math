import MathProofs.SequentialNarrowCurvatureQuadW47
import MathProofs.SequentialFastReplayW43

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxRecDepth 10000
set_option maxHeartbeats 3600000

def narrowObsCachedAtW47 (n : ℕ) (q : QNode n) : Option ShiftObsCachedW40 := do
  let Z := ratBox (quadNodeQ 0 4 n q)
  let G ← fastPhi fineExpW38 Z
  some ⟨Z, ratBox (quadWeightQ 0 4 n q), G⟩

def narrowObsFastW47 (n : ℕ) (q : QNode n) : Option ShiftObsCachedW40 := do
  let Z := ratBox (quadNodeQ 0 4 n q)
  let G ← fastPhi memoExpOneSideW43 Z
  some ⟨Z, ratBox (quadWeightQ 0 4 n q), G⟩

theorem narrowObsFast_eq_w47 (n : ℕ) (q : QNode n) :
    narrowObsFastW47 n q = narrowObsCachedAtW47 n q := by
  simp only [narrowObsFastW47, narrowObsCachedAtW47, memoExpOneSide_eq_w38]

theorem narrowObsCachedAt_parts_w47 {n : ℕ} {q : QNode n} {C : ShiftObsCachedW40}
    (h : narrowObsCachedAtW47 n q = some C) :
    C.z = ratBox (quadNodeQ 0 4 n q) ∧ C.weight = ratBox (quadWeightQ 0 4 n q) ∧
    fastPhi fineExpW38 C.z = some C.gaussian := by
  unfold narrowObsCachedAtW47 at h
  cases hg : fastPhi fineExpW38 (ratBox (quadNodeQ 0 4 n q)) with
  | none => simp [hg] at h
  | some G =>
    have H : ⟨ratBox (quadNodeQ 0 4 n q),ratBox (quadWeightQ 0 4 n q),G⟩ = C :=
      Option.some.inj (by simpa [hg] using h)
    simp only [←H,hg,and_self]

abbrev NarrowCurvTimeW47 := QNode 9
abbrev NarrowCurvObsW47 := QNode 5

def narrowCurvObsIndexW47 (q : NarrowCurvObsW47) : ℕ :=
  q.1.val*20+q.2.1.val*2+(if q.2.2 then 1 else 0)

def narrowCurvChooseW47 (mask : ℕ) (q : NarrowCurvObsW47) : Bool :=
  mask.testBit (narrowCurvObsIndexW47 q)

def narrowCurvTimeBoxW47 (p : NarrowCurvTimeW47) : DyadicBox := ratBox (quadNodeQ 0 1 9 p)

def narrowCurvCoeffW47 (B W : DyadicBox) (p : NarrowCurvTimeW47) : Option DyadicBox :=
  dyadicNormK_w40 memoExpOneSideW43 B W (narrowCurvTimeBoxW47 p)

def narrowCurvObsPanelW47 (j : Fin 5) : List NarrowCurvObsW47 :=
  [j].product ((List.finRange 10).product [false,true])

def narrowCurvHybridNodeW47 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : ShiftObsCachedW40) (choose : Bool) : Option DyadicBox :=
  if choose then fixedNodeFastW43 K T C else fixedOldNodeFastW43 B W T C

def narrowCurvHybridChunkW47 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : NarrowCurvObsW47 → ShiftObsCachedW40) (choose : NarrowCurvObsW47 → Bool) (j : Fin 5) :
    Option DyadicBox :=
  sumBoxes (fun q ↦ narrowCurvHybridNodeW47 B W K T (C q) (choose q)) (narrowCurvObsPanelW47 j)

def narrowCurvHybridRowW47 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : NarrowCurvObsW47 → ShiftObsCachedW40) (choose : NarrowCurvObsW47 → Bool) (p : NarrowCurvTimeW47) :
    Option DyadicBox :=
  (sumBoxes (narrowCurvHybridChunkW47 B W K T C choose) (List.finRange 5)).map
    (fun s ↦ (ratBox (quadWeightQ 0 1 9 p)).mul s)

theorem narrowCurvHybridRow_from_chunks_w47 (B W K : DyadicBox) (T : FixedAffineW43)
    (C : NarrowCurvObsW47 → ShiftObsCachedW40) (choose : NarrowCurvObsW47 → Bool) (p : NarrowCurvTimeW47)
    (R : Fin 5 → DyadicBox) (h : ∀ j, narrowCurvHybridChunkW47 B W K T C choose j = some (R j)) :
    narrowCurvHybridRowW47 B W K T C choose p =
      (sumBoxes (fun j ↦ some (R j)) (List.finRange 5)).map
        (fun s ↦ (ratBox (quadWeightQ 0 1 9 p)).mul s) := by
  unfold narrowCurvHybridRowW47
  rw [show narrowCurvHybridChunkW47 B W K T C choose = fun j ↦ some (R j) from funext h]

theorem narrowCurvOld_node_eq_w47 (A B W U : DyadicBox) (q : NarrowCurvObsW47)
    (C : ShiftObsCachedW40) (h : narrowObsCachedAtW47 5 q = some C) :
    fixedOldNodeFastW43 B W (fixedAffineDataW43 A B U) C =
    (dyadicShiftedFixedFirstW39 fineExpW38 A B W U (ratBox (quadNodeQ 0 4 5 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 4 5 q)).mul D) := by
  obtain ⟨hz,hw,hg⟩ := narrowObsCachedAt_parts_w47 h
  rw [←hz,←hw]
  unfold fixedOldNodeFastW43 fixedAffineDataW43 dyadicShiftedFixedFirstW39
  simp only [mulFastLeft_eq_w43,memoExpOneSide_eq_w38,hg]
  cases dyadicFixedStateWeightW39 fineExpW38 B W U (C.z.add (A.mul U)) <;>
    cases dyadicFixedStateWeightW39 fineExpW38 B W U (C.z.neg.add (A.mul U)) <;> rfl

theorem narrowCurvFast_node_eq_w47 (A B K U : DyadicBox) (q : NarrowCurvObsW47)
    (C : ShiftObsCachedW40) (h : narrowObsCachedAtW47 5 q = some C) :
    fixedNodeFastW43 K (fixedAffineDataW43 A B U) C =
    (dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 4 5 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 4 5 q)).mul D) := by
  rw [fixedNodeFast_eq_w43]
  obtain ⟨hz,hw,hg⟩ := narrowObsCachedAt_parts_w47 h
  rw [←hz,←hw]
  unfold shiftFixedNodeCacheW40 dyadicShiftFixedWithK_w40
  simp only [hg]
  cases dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.add (A.mul U)) <;>
    cases dyadicNormBranchW40 fineExpW38 K (B.mul U) (C.z.neg.add (A.mul U)) <;> rfl

noncomputable section
theorem narrowCurvHybrid_node_sound_w47 {A B W K U D : DyadicBox} {a b w u : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (hu : U.Holds u) (hk : dyadicNormK_w40 memoExpOneSideW43 B W U = some K)
    (q : NarrowCurvObsW47) (C : ShiftObsCachedW40)
    (hC : narrowObsCachedAtW47 5 q = some C) (choose : Bool)
    (h : narrowCurvHybridNodeW47 B W K (fixedAffineDataW43 A B U) C choose = some D) :
    D.Holds (compositeWeight 0 4 5 q *
      shiftedFixedStateFirstW39 a b w u (compositeNode 0 4 5 q)) := by
  have hZ : (ratBox (quadNodeQ 0 4 5 q)).Holds (compositeNode 0 4 5 q) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 4 5 q)
  have hW : (ratBox (quadWeightQ 0 4 5 q)).Holds (compositeWeight 0 4 5 q) := by
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 4 5 q)
  change (if choose = true then _ else _) = some D at h
  cases choose
  · simp only [Bool.false_eq_true,ite_false,narrowCurvOld_node_eq_w47 A B W U q C hC] at h
    cases hh : dyadicShiftedFixedFirstW39 fineExpW38 A B W U (ratBox (quadNodeQ 0 4 5 q)) with
    | none => simp [hh] at h
    | some P =>
      have E : (ratBox (quadWeightQ 0 4 5 q)).mul P = D :=
        Option.some.inj (by simpa [hh] using h)
      rw [←E]
      exact holds_mul hW (dyadicShiftedFixedFirst_sound_w39 fineExp_sound_w38 ha hb hw hu hZ hw0 hh)
  · simp only [if_true,narrowCurvFast_node_eq_w47 A B K U q C hC] at h
    have hk' := dyadicNormK_sound_w40 (memoExpOneSide_eq_w38 ▸ fineExp_sound_w38) hb hw hu hk
    cases hh : dyadicShiftFixedWithK_w40 fineExpW38 A B K U (ratBox (quadNodeQ 0 4 5 q)) with
    | none => simp [hh] at h
    | some P =>
      have E : (ratBox (quadWeightQ 0 4 5 q)).mul P = D :=
        Option.some.inj (by simpa [hh] using h)
      rw [←E]
      exact holds_mul hW (dyadicShiftFixedWithK_sound_w40 fineExp_sound_w38 ha hb hk' hu hZ hw0 hh)

private theorem narrowCurvObsSum (g : NarrowCurvObsW47 → ℝ) :
    ((List.finRange 5).map fun j ↦ ((narrowCurvObsPanelW47 j).map g).sum).sum = ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange 5 = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [narrowCurvObsPanelW47,List.product]

theorem narrowCurvHybrid_row_sound_w47 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : NarrowCurvTimeW47) (C : NarrowCurvObsW47 → ShiftObsCachedW40) (choose : NarrowCurvObsW47 → Bool)
    (hC : ∀ q, narrowObsCachedAtW47 5 q = some (C q)) (hk : narrowCurvCoeffW47 B W p = some K)
    (h : narrowCurvHybridRowW47 B W K (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p)) C choose p = some D) :
    D.Holds (compositeWeight 0 1 9 p * ∑ q : NarrowCurvObsW47,
      compositeWeight 0 4 5 q * shiftedFixedStateFirstW39 a b w
        (compositeNode 0 1 9 p) (compositeNode 0 4 5 q)) := by
  let g (q : NarrowCurvObsW47) := compositeWeight 0 4 5 q *
    shiftedFixedStateFirstW39 a b w (compositeNode 0 1 9 p) (compositeNode 0 4 5 q)
  let G (j : Fin 5) := ((narrowCurvObsPanelW47 j).map g).sum
  let R := sumBoxes (narrowCurvHybridChunkW47 B W K
    (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p)) C choose) (List.finRange 5)
  have hu : (narrowCurvTimeBoxW47 p).Holds (compositeNode 0 1 9 p) := by
    simpa [narrowCurvTimeBoxW47,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 9 p)
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 9 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 5).map G).sum) :=
      sumBoxes_sound _ _ _ (fun j _ Y hj ↦
        sumBoxes_sound _ _ _ (fun q _ Z hz ↦
          narrowCurvHybrid_node_sound_w47 ha hb hw hw0 hu hk q (C q) (hC q) (choose q) hz) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 9 p)).Holds (compositeWeight 0 1 9 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 9 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 9 p)).mul X).Holds
      (compositeWeight 0 1 9 p * ((List.finRange 5).map fun j ↦ ((narrowCurvObsPanelW47 j).map g).sum).sum) at E
    rw [narrowCurvObsSum] at E
    exact E

theorem narrowCurvHybrid_from_rows_w47 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (C : NarrowCurvObsW47 → ShiftObsCachedW40) (choose : NarrowCurvTimeW47 → NarrowCurvObsW47 → Bool)
    (K R : NarrowCurvTimeW47 → DyadicBox)
    (hC : ∀ q, narrowObsCachedAtW47 5 q = some (C q))
    (hk : ∀ p, narrowCurvCoeffW47 B W p = some (K p))
    (hr : ∀ p, narrowCurvHybridRowW47 B W (K p)
      (fixedAffineDataW43 A B (narrowCurvTimeBoxW47 p)) C (choose p) p = some (R p)) :
    (∑ p : NarrowCurvTimeW47, (R p).lower) ≤ shiftFixedFirstQuadratureNarrowW47 a b w := by
  unfold shiftFixedFirstQuadratureNarrowW47
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦
    (narrowCurvHybrid_row_sound_w47 ha hb hw hw0 p C (choose p) hC (hk p) (hr p)).1

#print axioms narrowCurvHybrid_from_rows_w47
end
end MathProofs.SequentialRobustLearning
