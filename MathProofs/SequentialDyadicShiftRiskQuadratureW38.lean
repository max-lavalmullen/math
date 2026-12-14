import MathProofs.SequentialShiftRiskQuadratureW38
import MathProofs.SequentialDyadicFineResidualW38
import MathProofs.SequentialDyadicShiftRiskCoreW38

/-! Exact integer enclosure of the compressed, shifted point-risk quadrature rule.
All row values remain obligations until independently checked in Lean. -/
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1200000

abbrev ShiftRiskTimeW38 := QNode 29
abbrev ShiftRiskObsW38 := QNode 13

def shiftRiskObsPanelW38 (j : Fin 13) : List ShiftRiskObsW38 :=
  [j].product ((List.finRange 10).product [false,true])

def shiftRiskQuadNodeW38 (A B W : DyadicBox) (p : ShiftRiskTimeW38) (q : ShiftRiskObsW38) : Option DyadicBox :=
  (shiftRiskCoreW38 fineExpW38 A B W (ratBox (quadNodeQ 0 1 29 p))
    (ratBox (quadNodeQ 0 6 13 q))).map (fun D ↦ (ratBox (quadWeightQ 0 6 13 q)).mul D)

def shiftRiskQuadChunkW38 (A B W : DyadicBox) (p : ShiftRiskTimeW38) (j : Fin 13) : Option DyadicBox :=
  sumBoxes (shiftRiskQuadNodeW38 A B W p) (shiftRiskObsPanelW38 j)

def shiftRiskQuadRowW38 (A B W : DyadicBox) (p : ShiftRiskTimeW38) : Option DyadicBox :=
  (sumBoxes (shiftRiskQuadChunkW38 A B W p) (List.finRange 13)).map
    (fun D ↦ (ratBox (quadWeightQ 0 1 29 p)).mul D)


noncomputable section

theorem shift_risk_quad_node_sound_w38 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftRiskTimeW38) (q : ShiftRiskObsW38) {D : DyadicBox}
    (h : shiftRiskQuadNodeW38 A B W p q = some D) :
    D.Holds (compositeWeight 0 6 13 q *
      shiftedRiskKernelW38 a b w (compositeNode 0 1 29 p) (compositeNode 0 6 13 q)) := by
  let u := compositeNode 0 1 29 p
  let z := compositeNode 0 6 13 q
  have hu0 : 0 ≤ u := (panelNode_mem zero_le_one (by decide : 0 < 29) p.1.isLt
    (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
      split
      · exact positivePanelNode_mem _
      · exact negativePanelNode_mem _)).1
  have hU : (ratBox (quadNodeQ 0 1 29 p)).Holds u := by
    simpa [u,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 29 p)
  have hZ : (ratBox (quadNodeQ 0 6 13 q)).Holds z := by
    simpa [z,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 6 13 q)
  let R := shiftRiskCoreW38 fineExpW38 A B W (ratBox (quadNodeQ 0 1 29 p))
    (ratBox (quadNodeQ 0 6 13 q))
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 6 13 q)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    rw [←hD]
    have hW : (ratBox (quadWeightQ 0 6 13 q)).Holds (compositeWeight 0 6 13 q) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 6 13 q)
    exact holds_mul hW (shiftRiskCore_sound_w38 fineExp_sound_w38 ha hb hw hU hZ ha0 hb0 hu0 hw0 hr)

private theorem shift_risk_obs_sum_w38 (g : ShiftRiskObsW38 → ℝ) :
    ((List.finRange 13).map fun j ↦ ((shiftRiskObsPanelW38 j).map g).sum).sum =
      ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange 13 = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [shiftRiskObsPanelW38,List.product]

theorem shift_risk_quad_row_sound_w38 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftRiskTimeW38) {D : DyadicBox} (h : shiftRiskQuadRowW38 A B W p = some D) :
    D.Holds (compositeWeight 0 1 29 p * ∑ q : ShiftRiskObsW38,
      compositeWeight 0 6 13 q * shiftedRiskKernelW38 a b w
        (compositeNode 0 1 29 p) (compositeNode 0 6 13 q)) := by
  let g (q : ShiftRiskObsW38) := compositeWeight 0 6 13 q *
    shiftedRiskKernelW38 a b w (compositeNode 0 1 29 p) (compositeNode 0 6 13 q)
  let G (j : Fin 13) := ((shiftRiskObsPanelW38 j).map g).sum
  let R := sumBoxes (shiftRiskQuadChunkW38 A B W p) (List.finRange 13)
  unfold shiftRiskQuadRowW38 at h
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 29 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 13).map G).sum) := by
      exact sumBoxes_sound _ _ _ (fun j _ B hj ↦
        sumBoxes_sound _ _ _ (fun q _ C hq ↦ shift_risk_quad_node_sound_w38 ha hb hw ha0 hb0 hw0 p q hq) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 29 p)).Holds (compositeWeight 0 1 29 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 29 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 29 p)).mul X).Holds
      (compositeWeight 0 1 29 p * ((List.finRange 13).map fun j ↦ ((shiftRiskObsPanelW38 j).map g).sum).sum) at E
    rw [shift_risk_obs_sum_w38] at E
    exact E

theorem shiftRisk_upper_from_rows_w38 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w)
    (ha0 : 0 ≤ a) (haM : |a| ≤ 11/4) (hb0 : 0 ≤ b) (hbM : |b| ≤ 9/4)
    (hw0 : w ∈ Ioo 0 1) (R : ShiftRiskTimeW38 → DyadicBox)
    (hR : ∀ p, shiftRiskQuadRowW38 A B W p = some (R p)) :
    J a b w ≤ (∑ p : ShiftRiskTimeW38, (R p).upper)+54002/10^8 := by
  have h := shiftedRisk_upper_rule_w38 haM hbM hw0
  apply h.trans
  apply add_le_add_right
  unfold shiftRiskQuadratureW38
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦ (shift_risk_quad_row_sound_w38 ha hb hw ha0 hb0 hw0 p (hR p)).2

#print axioms shiftRisk_upper_from_rows_w38
end
end MathProofs.SequentialRobustLearning
