import MathProofs.SequentialDyadicSlopeEntropyW33

open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1200000

def slopeEntropyWeightedNode {n : ℕ} (B W : DyadicBox) (hint : QNode n → DyadicBox × DyadicBox)
    (p : QNode n) : Option DyadicBox :=
  (slopeEntropyTerminalNode B W (entropyNodeZ p) (hint p).1 (hint p).2).map
    ((entropyNodeWeight p).mul)

theorem slopeEntropyWeightedNode_sound {n : ℕ} {B W Z : DyadicBox} {b w : ℝ}
    {hint : QNode n → DyadicBox × DyadicBox} (p : QNode n)
    (hB : B.Holds b) (hW : W.Holds w) (hw : w ∈ Ioo 0 1)
    (hp : slopeEntropyWeightedNode B W hint p = some Z) :
    Z.Holds (compositeWeight 0 10 n p*slopeEntropyDensity b w 1 (compositeNode 0 10 n p)) := by
  have hZ : (entropyNodeZ p).Holds (compositeNode 0 10 n p) := by
    simpa [entropyNodeZ,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 10 n p)
  have hC : (entropyNodeWeight p).Holds (compositeWeight 0 10 n p) := by
    simpa [entropyNodeWeight,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 10 n p)
  unfold slopeEntropyWeightedNode at hp
  cases hx : slopeEntropyTerminalNode B W (entropyNodeZ p) (hint p).1 (hint p).2 with
  | none => simp [hx] at hp
  | some X =>
    simp only [hx,Option.map_some,Option.some.injEq] at hp
    rw [←hp]
    exact holds_mul hC (slopeEntropyTerminalNode_sound hB hW hw hZ hx)

def slopeEntropySumBoxes {n : ℕ} (B W : DyadicBox) (hint : QNode n → DyadicBox × DyadicBox)
    (ps : List (QNode n)) : Option DyadicBox := sumBoxes (slopeEntropyWeightedNode B W hint) ps

private theorem slope_entropy_flatten {A B : Type} (s : List A) (f : A → List B) (g : B → ℝ) :
    ((s.flatMap f).map g).sum = (s.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem slope_entropy_composite_sound {n : ℕ} {B W : DyadicBox} {b w : ℝ}
    {hint : QNode n → DyadicBox × DyadicBox} (rows : Fin n → DyadicBox)
    (hB : B.Holds b) (hW : W.Holds w) (hw : w ∈ Ioo 0 1)
    (hR : ∀ j, slopeEntropySumBoxes B W hint (obsTile j) = some (rows j)) :
    (addBoxes rows (List.finRange n)).Holds (compositePanelRule 0 10 n (slopeEntropyDensity b w 1)) := by
  rw [compositePanelRule_eq_sum,←quadNodes_sum,quadNodes_partition,slope_entropy_flatten]
  exact addBoxes_sound _ (fun j _ ↦ sumBoxes_sound _ _ _ (fun p _ _ hp ↦
    slopeEntropyWeightedNode_sound p hB hW hw hp) (hR j))

#print axioms slope_entropy_composite_sound
end MathProofs.SequentialRobustLearning
