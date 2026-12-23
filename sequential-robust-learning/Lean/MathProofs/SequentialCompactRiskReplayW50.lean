import MathProofs.SequentialCompactRiskQuadW50
import MathProofs.SequentialNarrowCurvatureReplayW47

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 3400000

abbrev CompactRiskTimeW50 := QNode 17
abbrev CompactRiskObsW50 := QNode 7
def compactRiskTimeBoxW50 (p : CompactRiskTimeW50) : DyadicBox :=
  ratBox (quadNodeQ 0 1 17 p)
def compactRiskObsPanelW50 (j : Fin 7) : List CompactRiskObsW50 :=
  (((List.finRange 10).product [false,true]).map (Prod.mk j))

def compactRiskCoeffW50 (B W : DyadicBox) (p : CompactRiskTimeW50) : Option DyadicBox :=
  shiftRiskForecastCoeffW40 memoExpOneSideW43 B W (compactRiskTimeBoxW50 p)

def compactRiskChunkW50 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : CompactRiskObsW50 → ShiftObsCachedW40) (j : Fin 7) : Option DyadicBox :=
  sumBoxes (fun q ↦ shiftRiskNodeFastW43 T K (C q)) (compactRiskObsPanelW50 j)

def compactRiskRowW50 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : CompactRiskObsW50 → ShiftObsCachedW40) (p : CompactRiskTimeW50) : Option DyadicBox :=
  (sumBoxes (compactRiskChunkW50 T K C) (List.finRange 7)).map (fun s ↦ (ratBox (quadWeightQ 0 1 17 p)).mul s)

theorem compactRiskRow_from_chunks_w50 (T : ShiftAffineCachedW41) (K : DyadicBox)
    (C : CompactRiskObsW50 → ShiftObsCachedW40) (p : CompactRiskTimeW50) (Q : Fin 7 → DyadicBox)
    (h : ∀ j, compactRiskChunkW50 T K C j = some (Q j)) :
    compactRiskRowW50 T K C p =
      (sumBoxes (fun j ↦ some (Q j)) (List.finRange 7)).map (fun s ↦ (ratBox (quadWeightQ 0 1 17 p)).mul s) := by
  unfold compactRiskRowW50
  rw [show compactRiskChunkW50 T K C = fun j ↦ some (Q j) from funext h]

theorem compactRisk_node_eq_w50 (A B W U K : DyadicBox) (q : CompactRiskObsW50)
    (C : ShiftObsCachedW40) (hC : narrowObsCachedAtW47 7 q = some C)
    (hk : shiftRiskForecastCoeffW40 memoExpOneSideW43 B W U = some K) :
    shiftRiskNodeFastW43 (shiftAffineDataW41 A B U) K C =
    (shiftRiskCoreW38 fineExpW38 A B W U (ratBox (quadNodeQ 0 4 7 q))).map
      (fun D ↦ (ratBox (quadWeightQ 0 4 7 q)).mul D) := by
  rw [shiftRiskNodeFast_eq_w43]
  obtain ⟨hz,hw,hg⟩ := narrowObsCachedAt_parts_w47 hC
  rw [memoExpOneSide_eq_w38] at hk
  rw [shiftRiskCore_hoist_eq_w40 _ _ _ _ _ _ _ hk,←hz,←hw]
  unfold shiftRiskNodeAffineW41 affRiskBranchW41 affOraclePosW41 affForecastW41
    shiftRiskCoreHoistW40 shiftRiskBranchHoistW40 riskForecastWithCoeffW40 oraclePosRiskW38
    shiftAffineDataW41
  simp only [MemoLatticeW41.memoExp_eq_w41,hg]
  generalize fineExpW38 (((A.mul U).mul (absBoxRiskW38 (C.z.add (A.mul U)))).neg) = R₁
  generalize fineExpW38 (((B.mul U).mul (absBoxRiskW38 (C.z.add (A.mul U)))).neg) = R₂
  generalize fineExpW38 (((A.mul U).mul (absBoxRiskW38 (C.z.neg.add (A.mul U)))).neg) = R₃
  generalize fineExpW38 (((B.mul U).mul (absBoxRiskW38 (C.z.neg.add (A.mul U)))).neg) = R₄
  cases R₁ <;> cases R₂ <;> cases R₃ <;> cases R₄ <;> rfl

noncomputable section
theorem compactRisk_node_sound_w50 {A B W U K D : DyadicBox} {a b w u : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hu : U.Holds u)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hu0 : 0 ≤ u) (hw0 : w ∈ Ioo 0 1)
    (hk : shiftRiskForecastCoeffW40 memoExpOneSideW43 B W U = some K)
    (q : CompactRiskObsW50) (C : ShiftObsCachedW40) (hC : narrowObsCachedAtW47 7 q = some C)
    (h : shiftRiskNodeFastW43 (shiftAffineDataW41 A B U) K C = some D) :
    D.Holds (compositeWeight 0 4 7 q *
      shiftedRiskKernelW38 a b w u (compositeNode 0 4 7 q)) := by
  rw [compactRisk_node_eq_w50 A B W U K q C hC hk] at h
  have hZ : (ratBox (quadNodeQ 0 4 7 q)).Holds (compositeNode 0 4 7 q) := by
    simpa [quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 4 7 q)
  have hW : (ratBox (quadWeightQ 0 4 7 q)).Holds (compositeWeight 0 4 7 q) := by
    simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 4 7 q)
  cases hh : shiftRiskCoreW38 fineExpW38 A B W U (ratBox (quadNodeQ 0 4 7 q)) with
  | none => simp [hh] at h
  | some G =>
    have ee : (ratBox (quadWeightQ 0 4 7 q)).mul G = D :=
      Option.some.inj (by simpa [hh] using h)
    rw [←ee]
    exact holds_mul hW (shiftRiskCore_sound_w38 fineExp_sound_w38 ha hb hw hu hZ ha0 hb0 hu0 hw0 hh)

private theorem compactRiskObsSumW50 (g : CompactRiskObsW50 → ℝ) :
    ((List.finRange 7).map fun j ↦ ((compactRiskObsPanelW50 j).map g).sum).sum = ∑ q, g q := by
  rw [←quadNodes_sum]
  unfold quadNodes
  generalize List.finRange 7 = t
  induction t with
  | nil => rfl
  | cons j t ih =>
    change _ = (List.map g ((((List.finRange 10).product [false,true]).map
      (Prod.mk j)) ++ t.product ((List.finRange 10).product [false,true]))).sum
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append,←ih]
    simp [compactRiskObsPanelW50,List.product]

theorem compactRisk_row_sound_w50 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (p : CompactRiskTimeW50) (C : CompactRiskObsW50 → ShiftObsCachedW40)
    (hC : ∀ q, narrowObsCachedAtW47 7 q = some (C q)) (hk : compactRiskCoeffW50 B W p = some K)
    (h : compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K C p = some D) :
    D.Holds (compositeWeight 0 1 17 p * ∑ q : CompactRiskObsW50,
      compositeWeight 0 4 7 q * shiftedRiskKernelW38 a b w
        (compositeNode 0 1 17 p) (compositeNode 0 4 7 q)) := by
  let g (q : CompactRiskObsW50) := compositeWeight 0 4 7 q *
    shiftedRiskKernelW38 a b w (compositeNode 0 1 17 p) (compositeNode 0 4 7 q)
  let G (j : Fin 7) := ((compactRiskObsPanelW50 j).map g).sum
  let R := sumBoxes (compactRiskChunkW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K C) (List.finRange 7)
  have hu : (compactRiskTimeBoxW50 p).Holds (compositeNode 0 1 17 p) := by
    simpa [compactRiskTimeBoxW50,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 17 p)
  have hu0 : 0 ≤ compositeNode 0 1 17 p :=
    (panelNode_mem zero_le_one (by decide : 0 < 17) p.1.isLt
      (show (if p.2.2 then positivePanelNode p.2.1 else -positivePanelNode p.2.1) ∈ Icc (-1:ℝ) 1 by
        split
        · exact positivePanelNode_mem _
        · exact negativePanelNode_mem _)).1
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 17 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 7).map G).sum) :=
      sumBoxes_sound _ _ _ (fun j _ Y hj ↦
        sumBoxes_sound _ _ _ (fun q _ Z hz ↦
          compactRisk_node_sound_w50 ha hb hw hu ha0 hb0 hu0 hw0 hk q (C q) (hC q) hz) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 17 p)).Holds (compositeWeight 0 1 17 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 17 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 17 p)).mul X).Holds
      (compositeWeight 0 1 17 p * ((List.finRange 7).map fun j ↦ ((compactRiskObsPanelW50 j).map g).sum).sum) at E
    rw [compactRiskObsSumW50] at E
    exact E

theorem compactRisk_from_rows_w50 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (C : CompactRiskObsW50 → ShiftObsCachedW40)
    (K R : CompactRiskTimeW50 → DyadicBox)
    (hC : ∀ q, narrowObsCachedAtW47 7 q = some (C q))
    (hk : ∀ p, compactRiskCoeffW50 B W p = some (K p))
    (hr : ∀ p, compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) (K p) C p = some (R p)) :
    shiftRiskQuadratureFourW50 a b w ≤ ∑ p : CompactRiskTimeW50, (R p).upper := by
  unfold shiftRiskQuadratureFourW50
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦
    (compactRisk_row_sound_w50 ha hb hw hw0 ha0 hb0 p C hC (hk p) (hr p)).2


#print axioms compactRisk_from_rows_w50
#print axioms compactRisk_node_sound_w50
end
end MathProofs.SequentialRobustLearning
