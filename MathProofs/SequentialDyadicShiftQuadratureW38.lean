import MathProofs.SequentialShiftStateQuadratureW38
import MathProofs.SequentialDyadicFineResidualW38
import MathProofs.SequentialDyadicShiftState

/-! Exact integer enclosure of the compressed, shifted quadrature rule.
All row values remain obligations until independently checked in Lean. -/
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1200000

abbrev ShiftTimeW38 := QNode 36
abbrev ShiftObsW38 := QNode 14

def shiftObsPanelW38 (j : Fin 14) : List ShiftObsW38 :=
  [j].product ((List.finRange 10).product [false,true])

def shiftQuadNodeW38 (A B W : DyadicBox) (p : ShiftTimeW38) (q : ShiftObsW38) : Option DyadicBox :=
  (shiftedStateCellCore fineExpW38 A B W (ratBox (quadNodeQ 0 1 36 p))
    (ratBox (quadNodeQ 0 6 14 q))).map (fun D ↦ (ratBox (quadWeightQ 0 6 14 q)).mul D)

def shiftQuadChunkW38 (A B W : DyadicBox) (p : ShiftTimeW38) (j : Fin 14) : Option DyadicBox :=
  sumBoxes (shiftQuadNodeW38 A B W p) (shiftObsPanelW38 j)

def shiftQuadRowW38 (A B W : DyadicBox) (p : ShiftTimeW38) : Option DyadicBox :=
  (sumBoxes (shiftQuadChunkW38 A B W p) (List.finRange 14)).map
    (fun D ↦ (ratBox (quadWeightQ 0 1 36 p)).mul D)

def shiftQuadLiteralA : DyadicBox := ratio 11 2
def shiftQuadLiteralB : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def shiftQuadLiteralW : DyadicBox := ratio 47865 100000

noncomputable section

theorem shift_quad_node_sound_w38 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hb0 : 0 ≤ b) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftTimeW38) (q : ShiftObsW38) {D : DyadicBox}
    (h : shiftQuadNodeW38 A B W p q = some D) :
    D.Holds (compositeWeight 0 6 14 q *
      shiftStateKernel a b w (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)) := by
  let u := compositeNode 0 1 36 p
  let z := compositeNode 0 6 14 q
  have hu0 : 0 ≤ u := (panelNode_mem zero_le_one (by decide : 0 < 36) p.1.isLt
    (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1
  have hU : (ratBox (quadNodeQ 0 1 36 p)).Holds u := by
    simpa [u,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 36 p)
  have hZ : (ratBox (quadNodeQ 0 6 14 q)).Holds z := by
    simpa [z,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 14 q)
  let R := shiftedStateCellCore fineExpW38 A B W (ratBox (quadNodeQ 0 1 36 p))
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
    exact holds_mul hW (shiftedStateCellCore_sound fineExp_sound_w38 ha hb hw hU hZ hb0 hw0 hu0 hr)

private theorem shift_quad_obs_sum_w38 (g : ShiftObsW38 → ℝ) :
    ((List.finRange 14).map fun j ↦ ((shiftObsPanelW38 j).map g).sum).sum =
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
    simp [shiftObsPanelW38,List.product]

theorem shift_quad_row_sound_w38 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hb0 : 0 ≤ b) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftTimeW38) {D : DyadicBox} (h : shiftQuadRowW38 A B W p = some D) :
    D.Holds (compositeWeight 0 1 36 p * ∑ q : ShiftObsW38,
      compositeWeight 0 6 14 q * shiftStateKernel a b w
        (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)) := by
  let g (q : ShiftObsW38) := compositeWeight 0 6 14 q *
    shiftStateKernel a b w (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)
  let G (j : Fin 14) := ((shiftObsPanelW38 j).map g).sum
  let R := sumBoxes (shiftQuadChunkW38 A B W p) (List.finRange 14)
  unfold shiftQuadRowW38 at h
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 36 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 14).map G).sum) := by
      exact sumBoxes_sound _ _ _ (fun j _ B hj ↦
        sumBoxes_sound _ _ _ (fun q _ C hq ↦ shift_quad_node_sound_w38 ha hb hw hb0 hw0 p q hq) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 36 p)).Holds (compositeWeight 0 1 36 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 36 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 36 p)).mul X).Holds
      (compositeWeight 0 1 36 p * ((List.finRange 14).map fun j ↦ ((shiftObsPanelW38 j).map g).sum).sum) at E
    rw [shift_quad_obs_sum_w38] at E
    exact E

theorem shiftQuad_cutoff_from_rows_w38 {b w : ℝ}
    (hb : b ∈ Icc (2211/1000 : ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000 : ℝ) (47877/100000))
    (R : ShiftTimeW38 → DyadicBox)
    (hR : ∀ p, shiftQuadRowW38 shiftQuadLiteralA shiftQuadLiteralB shiftQuadLiteralW p = some (R p))
    (hbound : (∑ p : ShiftTimeW38, (R p).upper) < (2466802:ℝ)/10^8) :
    saddleStateError (11/2) b w < (246681:ℝ)/10^7 := by
  apply appendix_state_margin_of_shifted_rows_w38 hb hw
  have hA : shiftQuadLiteralA.Holds (11/2:ℝ) := by
    simpa only [shiftQuadLiteralA] using holds_ratio 11 2 (by decide)
  have hB : shiftQuadLiteralB.Holds b := holds_hull_between
    (holds_ratio 2211 1000 (by decide)) (holds_ratio 2212 1000 (by decide)) hb.1 hb.2
  have hW : shiftQuadLiteralW.Holds (47865/100000:ℝ) := by
    simpa only [shiftQuadLiteralW] using holds_ratio 47865 100000 (by decide)
  unfold shiftStateQuadratureW38
  simp_rw [compositePanelRule_eq_sum]
  exact (Finset.sum_le_sum fun p _ ↦ (shift_quad_row_sound_w38 hA hB hW
    (by linarith [hb.1]) (by norm_num) p (hR p)).2).trans_lt hbound

#print axioms shift_quad_row_sound_w38
#print axioms shiftQuad_cutoff_from_rows_w38
end
end MathProofs.SequentialRobustLearning
