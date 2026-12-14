import MathProofs.SequentialShiftObsCacheW40
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1550000

def shiftFixedHybridNodeW40 (A B W K : DyadicBox) (p : ShiftFixedTimeW39)
    (cache : ShiftFixedObsW39 → ShiftObsCachedW40) (chooseFast : ShiftFixedObsW39 → Bool)
    (q : ShiftFixedObsW39) : Option DyadicBox :=
  if chooseFast q then shiftFixedNodeCacheW40 A B K (shiftFixedBoxTimeW40 p) (cache q)
  else shiftFixedNodeW39 A B W p q

def shiftFixedHybridChunkW40 (A B W K : DyadicBox) (p : ShiftFixedTimeW39)
    (cache : ShiftFixedObsW39 → ShiftObsCachedW40) (chooseFast : ShiftFixedObsW39 → Bool)
    (j : Fin 14) : Option DyadicBox :=
  sumBoxes (shiftFixedHybridNodeW40 A B W K p cache chooseFast) (shiftFixedObsPanelW39 j)

/-- The mask is an untrusted suggestion. The kernel only needs the equality
for the elected node; no assertion that the chosen branch is better. -/
theorem shift_fixed_hybrid_node_sound_w40 {A B W K : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftFixedTimeW39) (T : ShiftFixedObsW39 → ShiftObsCachedW40)
    (chooseFast : ShiftFixedObsW39 → Bool) (q : ShiftFixedObsW39)
    (ht : shiftObsCachedAtW40 14 q = some (T q))
    (hk : shiftFixedFastKAtW40 B W p = some K)
    {D : DyadicBox} (h : shiftFixedHybridNodeW40 A B W K p T chooseFast q = some D) :
    D.Holds (compositeWeight 0 6 14 q *
      shiftedFixedStateFirstW39 a b w (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)) := by
  unfold shiftFixedHybridNodeW40 at h
  split at h
  · rw [shiftFixedNodeCache_eq_w40 ht] at h
    have hu : (shiftFixedBoxTimeW40 p).Holds (compositeNode 0 1 36 p) := by
      simpa [shiftFixedBoxTimeW40,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 1 36 p)
    exact shift_fixed_fast_node_sound_w40 ha hb
      (dyadicNormK_sound_w40 fineExp_sound_w38 hb hw hu hk) hu hw0 q h
  · exact shift_fixed_node_sound_w39 ha hb hw hw0 p q h

private theorem hybrid_obs_sum_w40 (g : ShiftFixedObsW39 → ℝ) :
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

theorem shift_fixed_hybrid_row_sound_w40 {A B W K D : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (p : ShiftFixedTimeW39) (T : ShiftFixedObsW39 → ShiftObsCachedW40)
    (chooseFast : ShiftFixedObsW39 → Bool)
    (ht : ∀ q, shiftObsCachedAtW40 14 q = some (T q))
    (hk : shiftFixedFastKAtW40 B W p = some K)
    (h : (sumBoxes (shiftFixedHybridChunkW40 A B W K p T chooseFast) (List.finRange 14)).map
       (fun Q ↦ (ratBox (quadWeightQ 0 1 36 p)).mul Q) = some D) :
    D.Holds (compositeWeight 0 1 36 p * ∑ q : ShiftFixedObsW39,
      compositeWeight 0 6 14 q * shiftedFixedStateFirstW39 a b w
        (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)) := by
  let g (q : ShiftFixedObsW39) := compositeWeight 0 6 14 q *
    shiftedFixedStateFirstW39 a b w (compositeNode 0 1 36 p) (compositeNode 0 6 14 q)
  let G (j : Fin 14) := ((shiftFixedObsPanelW39 j).map g).sum
  let R := sumBoxes (shiftFixedHybridChunkW40 A B W K p T chooseFast) (List.finRange 14)
  change R.map _ = some D at h
  cases hr : R with
  | none => simp [hr] at h
  | some X =>
    have hD : (ratBox (quadWeightQ 0 1 36 p)).mul X = D :=
      Option.some.inj (by simpa [hr] using h)
    have hX : X.Holds (((List.finRange 14).map G).sum) := by
      exact sumBoxes_sound _ _ _ (fun j _ Y hj ↦
        sumBoxes_sound _ _ _ (fun q _ C hq ↦
          shift_fixed_hybrid_node_sound_w40 ha hb hw hw0 p T chooseFast q (ht q) hk hq) hj) hr
    have hW : (ratBox (quadWeightQ 0 1 36 p)).Holds (compositeWeight 0 1 36 p) := by
      simpa [quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 1 36 p)
    rw [←hD]
    have E := holds_mul hW hX
    change ((ratBox (quadWeightQ 0 1 36 p)).mul X).Holds
      (compositeWeight 0 1 36 p * ((List.finRange 14).map fun j ↦ ((shiftFixedObsPanelW39 j).map g).sum).sum) at E
    rw [hybrid_obs_sum_w40] at E
    exact E

theorem shift_fixed_hybrid_lower_from_rows_w40 {A B W : DyadicBox} {a b w : ℝ}
    (ha : A.Holds a) (hb : B.Holds b) (hw : W.Holds w) (hw0 : w ∈ Ioo 0 1)
    (T : ShiftFixedObsW39 → ShiftObsCachedW40)
    (choose : ShiftFixedTimeW39 → ShiftFixedObsW39 → Bool)
    (K R : ShiftFixedTimeW39 → DyadicBox)
    (ht : ∀ q, shiftObsCachedAtW40 14 q = some (T q))
    (hk : ∀ p, shiftFixedFastKAtW40 B W p = some (K p))
    (hR : ∀ p, (sumBoxes (shiftFixedHybridChunkW40 A B W (K p) p T (choose p)) (List.finRange 14)).map
       (fun Q ↦ (ratBox (quadWeightQ 0 1 36 p)).mul Q) = some (R p)) :
    (∑ p : ShiftFixedTimeW39, (R p).lower) ≤ shiftFixedFirstQuadratureW39 a b w := by
  unfold shiftFixedFirstQuadratureW39
  simp_rw [compositePanelRule_eq_sum]
  exact Finset.sum_le_sum fun p _ ↦
    (shift_fixed_hybrid_row_sound_w40 ha hb hw hw0 p T (choose p) ht (hk p) (hR p)).1

#print axioms shift_fixed_hybrid_lower_from_rows_w40
end MathProofs.SequentialRobustLearning
