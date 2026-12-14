import MathProofs.SequentialLongHighStateQuadW44
import MathProofs.SequentialFastReplayW43
import MathProofs.SequentialSmallCurvatureReplayW43
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 5000000

abbrev HighTimeW44 := QNode 25
abbrev HighObsW44 := QNode 10

def highTimeBoxW44 (p : HighTimeW44) : DyadicBox := ratBox (quadNodeQ 0 1 25 p)

def highObsPanelW44 (j : Fin 10) : List HighObsW44 :=
  (((List.finRange 10).product [false,true]).map (Prod.mk j))

def longHighCoeffW44 (B W : DyadicBox) (p : HighTimeW44) : Option DyadicBox :=
  shiftRiskForecastCoeffW40 memoExpOneSideW43 B W (highTimeBoxW44 p)

def longHighChunkW44 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : HighObsW44 → ShiftObsCachedW40) (j : Fin 10) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftHighStateNodeFastW43 T K (C q)) (highObsPanelW44 j)

def longHighRowW44 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : HighObsW44 → ShiftObsCachedW40) (p : HighTimeW44) : Option DyadicBox :=
  (sumBoxes (longHighChunkW44 T K C) (List.finRange 10)).map
    (fun s ↦ (ratBox (quadWeightQ 0 1 25 p)).mul s)

theorem longHighRow_from_chunks_w44 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : HighObsW44 → ShiftObsCachedW40) (p : HighTimeW44) (Q : Fin 10 → DyadicBox)
    (h : ∀ j, longHighChunkW44 T K C j = some (Q j)) :
    longHighRowW44 T K C p =
      (sumBoxes (fun j ↦ some (Q j)) (List.finRange 10)).map
        (fun s ↦ (ratBox (quadWeightQ 0 1 25 p)).mul s) := by
  unfold longHighRowW44
  rw [show longHighChunkW44 T K C = fun j ↦ some (Q j) from funext h]

theorem longHigh_node_eq_w44 (A B W U K : DyadicBox) (q : HighObsW44)
    (C : ShiftObsCachedW40) (hC : shiftObsCachedAtW40 10 q = some C)
    (hk : shiftRiskForecastCoeffW40 memoExpOneSideW43 B W U = some K) :
    shiftHighStateNodeFastW43 (shiftAffineDataW41 A B U) K C =
    (shiftedStateCellCore fineExpW38 A B W U (ratBox (quadNodeQ 0 6 10 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 6 10 q)).mul D) := by
  obtain ⟨hz,hw,hg⟩ := shiftObsCachedAt_parts_w40 hC
  rw [memoExpOneSide_eq_w38] at hk
  unfold shiftHighStateNodeFastW43 shiftedStateCellCore
  simp only [signedForecastFast_eq_w43,mulFastLeft_eq_w43,exactSquareFast_eq_w43,
    shiftAffineDataW41,MemoLatticeW41.memoExp_eq_w41,affSignedForecast_eq_w41]
  rw [←hz,←hw,hg]
  simp only [signedForecast_hoist_eq_w40 fineExpW38 B W U _ K hk]
  cases signedForecastHoistW40 fineExpW38 B U (C.z.add (A.mul U)) K <;>
    cases signedForecastHoistW40 fineExpW38 B U (C.z.neg.add (A.mul U)) K <;> rfl

noncomputable section
theorem longHigh_node_sound_w44 {A B W U K D : DyadicBox} {a b w u : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u)
    (hb0 : 0 ≤ b) (hu0 : 0 ≤ u) (hw0 : w ∈ Ioo 0 1)
    (hk : shiftRiskForecastCoeffW40 memoExpOneSideW43 B W U = some K)
    (q : HighObsW44) (C : ShiftObsCachedW40) (hC : shiftObsCachedAtW40 10 q = some C)
    (h : shiftHighStateNodeFastW43 (shiftAffineDataW41 A B U) K C = some D) :
    D.Holds (compositeWeight 0 6 10 q *
      shiftStateKernel a b w u (compositeNode 0 6 10 q)) := by
  rw [longHigh_node_eq_w44 A B W U K q C hC hk] at h
  have hZ : (ratBox (quadNodeQ 0 6 10 q)).Holds (compositeNode 0 6 10 q) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 10 q)
  have hW : (ratBox (quadWeightQ 0 6 10 q)).Holds (compositeWeight 0 6 10 q) := by
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 6 10 q)
  cases hh : shiftedStateCellCore fineExpW38 A B W U (ratBox (quadNodeQ 0 6 10 q)) with
  | none => simp [hh] at h
  | some G =>
    have ee : (ratBox (quadWeightQ 0 6 10 q)).mul G = D :=
      Option.some.inj (by simpa [hh] using h)
    rw [←ee]
    exact holds_mul hW (shiftedStateCellCore_sound fineExp_sound_w38 ha hb hw hu hZ hb0 hw0 hu0 hh)

private theorem highObsSumW44 (g : HighObsW44 → ℝ) :
    ((List.finRange 10).map fun j ↦ ((highObsPanelW44 j).map g).sum).sum = ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  have E (t : List (Fin 10)) :
      (t.map (fun j ↦ ((highObsPanelW44 j).map g).sum)).sum =
        ((t.product ((List.finRange 10).product [false,true])).map g).sum := by
    induction t with
    | nil => rfl
    | cons j t ih =>
      change _ = (List.map g ((((List.finRange 10).product [false,true]).map
        (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
      rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
      rfl
  exact E _

theorem longHigh_row_sound_w44 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (hb0 : 0 ≤ b)
    (p : HighTimeW44) (C : HighObsW44 → ShiftObsCachedW40)
    (hC : ∀ q, shiftObsCachedAtW40 10 q = some (C q)) (hk : longHighCoeffW44 B W p = some K)
    (h : longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K C p = some D) :
    D.Holds (compositeWeight 0 1 25 p * ∑ q : HighObsW44,
      compositeWeight 0 6 10 q * shiftStateKernel a b w
        (compositeNode 0 1 25 p) (compositeNode 0 6 10 q)) := by
  let g (q : HighObsW44) := compositeWeight 0 6 10 q *
    shiftStateKernel a b w (compositeNode 0 1 25 p) (compositeNode 0 6 10 q)
  let G (j : Fin 10) := ((highObsPanelW44 j).map g).sum
  let R := sumBoxes (longHighChunkW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K C) (List.finRange 10)
  have hu : (highTimeBoxW44 p).Holds (compositeNode 0 1 25 p) := by
    simpa [highTimeBoxW44,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 25 p)
  have hu0 : 0 ≤ compositeNode 0 1 25 p :=
    (panelNode_mem zero_le_one (by decide : 0 < 25) p.1.isLt
      (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
        split
        · exact positivePanelNode_mem _
        · exact negativePanelNode_mem _)).1
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 25 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 10).map G).sum) :=
      sumBoxes_sound _ _ _ (fun j _ Y hj ↦
        sumBoxes_sound _ _ _ (fun q _ Z hz ↦
          longHigh_node_sound_w44 ha hb hw hu hb0 hu0 hw0 hk q (C q) (hC q) hz) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 25 p)).Holds (compositeWeight 0 1 25 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 25 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 25 p)).mul X).Holds
      (compositeWeight 0 1 25 p * ((List.finRange 10).map fun j ↦ ((highObsPanelW44 j).map g).sum).sum) at E
    rw [highObsSumW44] at E
    exact E

theorem longHigh_quad_upper_from_rows_w44 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (hb0 : 0 ≤ b) (C : HighObsW44 → ShiftObsCachedW40)
    (K R : HighTimeW44 → DyadicBox)
    (hC : ∀ q, shiftObsCachedAtW40 10 q = some (C q))
    (hk : ∀ p, longHighCoeffW44 B W p = some (K p))
    (hr : ∀ p, longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) (K p) C p = some (R p)) :
    shiftStateQuadratureLongW44 a b w ≤ ∑ p : HighTimeW44, (R p).upper := by
  unfold shiftStateQuadratureLongW44
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦
    (longHigh_row_sound_w44 ha hb hw hw0 hb0 p C hC (hk p) (hr p)).2


#print axioms longHigh_quad_upper_from_rows_w44
end
end MathProofs.SequentialRobustLearning
