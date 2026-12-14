import MathProofs.SequentialDyadicCoarseTile
import MathProofs.SequentialDyadicShortReplay
import MathProofs.SequentialDyadicZeroShortTransfer

/-! Assemble independently replayed observation panels. The partition
preserves each quadrature node exactly once. -/
open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 700000

private theorem sum_map_short_flatten {A B : Type} (s : List A) (f : A → List B) (g : B → ℝ) :
    ((s.flatMap f).map g).sum = (s.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.flatMap_cons, List.sum_append, ih]

noncomputable def shortContribution (b w : ℝ) (p : ShortTimeNode) (qs : List ShortObsNode) : ℝ :=
    compositeWeight 0 1 15 p * (qs.map (fun q ↦ compositeWeight 0 (11/2) 14 q *
      realAppendixKernel 0 0 b w (shortTime p) (shortObs q))).sum

theorem shortRow_partition (b w : ℝ) (p : ShortTimeNode) :
    shortContribution b w p (quadNodes 14) =
      ((List.finRange 14).map (fun k ↦ shortContribution b w p (obsTile k))).sum := by
  unfold shortContribution
  rw [quadNodes_partition,sum_map_short_flatten,List.sum_map_mul_left]

theorem shortRule_partition (b w : ℝ) :
    zeroRiskShortRule b w =
      ((quadNodes 15).map (fun p ↦ ((List.finRange 14).map (fun k ↦
        shortContribution b w p (obsTile k))).sum)).sum := by
  have hEq : zeroRiskShortRule b w =
      ((quadNodes 15).map (fun p ↦ shortContribution b w p (quadNodes 14))).sum := by
    unfold zeroRiskShortRule shortContribution shortTime shortObs
    simp_rw [compositePanelRule_eq_sum,←quadNodes_sum]
  rw [hEq]
  simp_rw [shortRow_partition]

def shortTileSum (tiles : ShortTimeNode → Fin 14 → DyadicBox) : DyadicBox :=
  addBoxes (fun p ↦ addBoxes (tiles p) (List.finRange 14)) (quadNodes 15)

theorem shortTileSum_sound (tiles : ShortTimeNode → Fin 14 → DyadicBox) {b w : ℝ}
    (ht : ∀ p k, (tiles p k).Holds (shortContribution b w p (obsTile k))) :
    (shortTileSum tiles).Holds (zeroRiskShortRule b w) := by
  rw [shortRule_partition]
  exact addBoxes_sound _ (fun p _ ↦ addBoxes_sound _ (fun k _ ↦ ht p k))


theorem shortRectSign_of_enclosure {b w : ℝ} {D : DyadicBox}
    (hb : |b| ≤ 9/4) (hw : w ∈ Ioo 0 1)
    (hE : D.Holds (zeroRiskShortRule b w))
    (hl : (285010:ℝ)/10^7 < D.lower - ((11/2:ℝ)*5)/10^13)
    (hu : D.upper + ((11/2:ℝ)*5)/10^13 + (8:ℝ)/10^8 < (285642:ℝ)/10^7) :
    (285010:ℝ)/10^7 < J 0 b w ∧ J 0 b w < (285642:ℝ)/10^7 := by
  have h := zeroRiskShortRule_full_enclosure hb hw
  exact ⟨by linarith only [h.1,hE.1,hl],by linarith only [h.2,hE.2,hu]⟩

#print axioms shortTileSum_sound
#print axioms shortRectSign_of_enclosure
end MathProofs.SequentialRobustLearning
