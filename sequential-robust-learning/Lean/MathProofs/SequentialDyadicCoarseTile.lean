import MathProofs.SequentialDyadicCoarseMaterialized

/-! Assemble independently replayed observation panels. The partition
preserves each quadrature node exactly once. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 700000

def obsTile {m : ℕ} (k : Fin m) : List (QNode m) :=
  ((List.finRange 10).product [false,true]).map (fun p ↦ (k,p))

theorem quadNodes_partition (m : ℕ) :
    quadNodes m = (List.finRange m).flatMap obsTile := rfl

private theorem sum_map_flatten {A B : Type} (s : List A) (f : A → List B) (g : B → ℝ) :
    ((s.flatMap f).map g).sum = (s.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.flatMap_cons, List.sum_append, ih]

noncomputable def coarseContribution (b w : ℝ) (p : CoarseTimeNode) (qs : List CoarseObsNode) : ℝ :=
    compositeWeight 0 1 36 p * (qs.map (fun q ↦ compositeWeight 0 14 35 q *
      realAppendixKernel 0 0 b w (coarseTime p) (coarseObs q))).sum

theorem coarseRow_partition (b w : ℝ) (p : CoarseTimeNode) :
    coarseContribution b w p (quadNodes 35) =
      ((List.finRange 35).map (fun k ↦ coarseContribution b w p (obsTile k))).sum := by
  unfold coarseContribution
  rw [quadNodes_partition,sum_map_flatten,List.sum_map_mul_left]

theorem coarseRule_partition (b w : ℝ) :
    zeroRiskCoarseRule b w =
      ((quadNodes 36).map (fun p ↦ ((List.finRange 35).map (fun k ↦
        coarseContribution b w p (obsTile k))).sum)).sum := by
  have hEq : zeroRiskCoarseRule b w =
      ((quadNodes 36).map (fun p ↦ coarseContribution b w p (quadNodes 35))).sum := by
    unfold zeroRiskCoarseRule coarseContribution coarseTime coarseObs
    simp_rw [compositePanelRule_eq_sum,←quadNodes_sum]
  rw [hEq]
  simp_rw [coarseRow_partition]

def coarseTileSum (tiles : CoarseTimeNode → Fin 35 → DyadicBox) : DyadicBox :=
  addBoxes (fun p ↦ addBoxes (tiles p) (List.finRange 35)) (quadNodes 36)

theorem coarseTileSum_sound (tiles : CoarseTimeNode → Fin 35 → DyadicBox) {b w : ℝ}
    (ht : ∀ p k, (tiles p k).Holds (coarseContribution b w p (obsTile k))) :
    (coarseTileSum tiles).Holds (zeroRiskCoarseRule b w) := by
  rw [coarseRule_partition]
  exact addBoxes_sound _ (fun p _ ↦ addBoxes_sound _ (fun k _ ↦ ht p k))

theorem coarseTileSum_full (tiles : CoarseTimeNode → Fin 35 → DyadicBox) {b w : ℝ}
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (ht : ∀ p k, (tiles p k).Holds (coarseContribution b w p (obsTile k))) :
    ((coarseTileSum tiles).add ((ratio (-986) (10^13)).hull (ratio 986 (10^13)))).Holds (J 0 b w) := by
  have hD := abs_le.mp (zeroRiskCoarseRule_full_error hb hw)
  have hL := holds_ratio (-986) (10^13) (by norm_num)
  have hU := holds_ratio 986 (10^13) (by norm_num)
  have hl : ((-986:ℤ):ℝ)/((10^13:ℤ):ℝ) ≤ J 0 b w - zeroRiskCoarseRule b w := by
    norm_num at hD ⊢
    exact hD.1
  have hu : J 0 b w - zeroRiskCoarseRule b w ≤ ((986:ℤ):ℝ)/((10^13:ℤ):ℝ) := by
    norm_num at hD ⊢
    exact hD.2
  have h := holds_add (coarseTileSum_sound tiles ht) (holds_hull_between hL hU hl hu)
  rwa [add_sub_cancel] at h

#print axioms coarseRule_partition
#print axioms coarseTileSum_full
end MathProofs.SequentialRobustLearning
