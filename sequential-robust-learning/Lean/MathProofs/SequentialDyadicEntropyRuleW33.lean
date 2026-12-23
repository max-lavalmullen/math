import MathProofs.SequentialDyadicEntropyW33
import MathProofs.SequentialDyadicCoarseTile

open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1100000

def entropyNodeZ {n : ℕ} (p : QNode n) : DyadicBox := ratBox (quadNodeQ 0 10 n p)
def entropyNodeWeight {n : ℕ} (p : QNode n) : DyadicBox := ratBox (quadWeightQ 0 10 n p)

def entropyWeightedNode {n : ℕ} (B W : DyadicBox) (hint : QNode n → DyadicBox × DyadicBox)
    (p : QNode n) : Option DyadicBox :=
  (entropyTerminalNode B W (entropyNodeZ p) (hint p).1 (hint p).2).map
    ((entropyNodeWeight p).mul)

theorem entropyWeightedNode_sound {n : ℕ} {B W Z : DyadicBox} {b w : ℝ}
    {hint : QNode n → DyadicBox × DyadicBox} (p : QNode n)
    (hB : B.Holds b) (hW : W.Holds w) (hw : w ∈ Ioo 0 1)
    (hp : entropyWeightedNode B W hint p = some Z) :
    Z.Holds (compositeWeight 0 10 n p*gapEntropyDensity b w 1 (compositeNode 0 10 n p)) := by
  have hZ : (entropyNodeZ p).Holds (compositeNode 0 10 n p) := by
    simpa [entropyNodeZ,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 10 n p)
  have hC : (entropyNodeWeight p).Holds (compositeWeight 0 10 n p) := by
    simpa [entropyNodeWeight,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 10 n p)
  unfold entropyWeightedNode at hp
  cases hx : entropyTerminalNode B W (entropyNodeZ p) (hint p).1 (hint p).2 with
  | none => simp [hx] at hp
  | some X =>
    simp only [hx,Option.map_some,Option.some.injEq] at hp
    rw [←hp]
    exact holds_mul hC (entropyTerminalNode_sound hB hW hw hZ hx)

def entropySumBoxes {n : ℕ} (B W : DyadicBox) (hint : QNode n → DyadicBox × DyadicBox) :
    List (QNode n) → Option DyadicBox
  | [] => some (integer 0)
  | p::ps => do
    let x ← entropyWeightedNode B W hint p
    let y ← entropySumBoxes B W hint ps
    pure (x.add y)

theorem entropySumBoxes_sound {n : ℕ} {B W Z : DyadicBox} {b w : ℝ}
    {hint : QNode n → DyadicBox × DyadicBox} {ps : List (QNode n)}
    (hB : B.Holds b) (hW : W.Holds w) (hw : w ∈ Ioo 0 1)
    (hp : entropySumBoxes B W hint ps = some Z) :
    Z.Holds ((ps.map fun p ↦ compositeWeight 0 10 n p*
      gapEntropyDensity b w 1 (compositeNode 0 10 n p)).sum) := by
  induction ps generalizing Z with
  | nil =>
    have e := Option.some.inj (show some (integer 0) = some Z from hp)
    rw [←e]
    simpa using holds_integer 0
  | cons q qs ih =>
    unfold entropySumBoxes at hp
    cases hx : entropyWeightedNode B W hint q with
    | none => simp [hx] at hp
    | some X =>
      cases hy : entropySumBoxes B W hint qs with
      | none => simp [hx,hy] at hp
      | some Y =>
        rw [hx,hy] at hp
        change some (X.add Y) = some Z at hp
        rw [←Option.some.inj hp,List.map_cons,List.sum_cons]
        exact holds_add (entropyWeightedNode_sound q hB hW hw hx) (ih hy)

private theorem entropy_sum_flatten {A B : Type} (s : List A) (f : A → List B) (g : B → ℝ) :
    ((s.flatMap f).map g).sum = (s.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem entropy_composite_sound {n : ℕ} {B W : DyadicBox} {b w : ℝ}
    {hint : QNode n → DyadicBox × DyadicBox} (rows : Fin n → DyadicBox)
    (hB : B.Holds b) (hW : W.Holds w) (hw : w ∈ Ioo 0 1)
    (hR : ∀ j, entropySumBoxes B W hint (obsTile j) = some (rows j)) :
    (addBoxes rows (List.finRange n)).Holds (compositePanelRule 0 10 n (gapEntropyDensity b w 1)) := by
  rw [compositePanelRule_eq_sum,←quadNodes_sum,quadNodes_partition,entropy_sum_flatten]
  exact addBoxes_sound _ (fun j _ ↦ entropySumBoxes_sound hB hW hw (hR j))

#print axioms entropy_composite_sound
end MathProofs.SequentialRobustLearning
