import MathProofs.SequentialDyadicEntropyWeightW34
import MathProofs.SequentialDyadicEntropyRuleW33
import MathProofs.SequentialDyadicCoarseTile

open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
set_option maxHeartbeats 1100000

def weightWeightedNode {n : ℕ} (B W : DyadicBox)
    (p : QNode n) : Option DyadicBox :=
  (entropyWeightNode B W (entropyNodeZ p)).map
    ((entropyNodeWeight p).mul)

theorem weightWeightedNode_sound {n : ℕ} {B W Z : DyadicBox} {b w : ℝ}
    (p : QNode n)
    (hB : B.Holds b) (hW : W.Holds w)
    (hp : weightWeightedNode B W p = some Z) :
    Z.Holds (compositeWeight 0 10 n p*entropyWeightDensity b w (compositeNode 0 10 n p)) := by
  have hZ : (entropyNodeZ p).Holds (compositeNode 0 10 n p) := by
    simpa [entropyNodeZ,quadNodeQ_cast] using holds_ratBox (quadNodeQ 0 10 n p)
  have hC : (entropyNodeWeight p).Holds (compositeWeight 0 10 n p) := by
    simpa [entropyNodeWeight,quadWeightQ_cast] using holds_ratBox (quadWeightQ 0 10 n p)
  unfold weightWeightedNode at hp
  cases hx : entropyWeightNode B W (entropyNodeZ p) with
  | none => simp [hx] at hp
  | some X =>
    simp only [hx,Option.map_some,Option.some.injEq] at hp
    rw [←hp]
    exact holds_mul hC (entropyWeightNode_sound hB hW hZ hx)

def weightSumBoxes {n : ℕ} (B W : DyadicBox) :
    List (QNode n) → Option DyadicBox
  | [] => some (integer 0)
  | p::ps => do
    let x ← weightWeightedNode B W p
    let y ← weightSumBoxes B W ps
    pure (x.add y)

theorem weightSumBoxes_sound {n : ℕ} {B W Z : DyadicBox} {b w : ℝ}
    {ps : List (QNode n)}
    (hB : B.Holds b) (hW : W.Holds w)
    (hp : weightSumBoxes B W ps = some Z) :
    Z.Holds ((ps.map fun p ↦ compositeWeight 0 10 n p*
      entropyWeightDensity b w (compositeNode 0 10 n p)).sum) := by
  induction ps generalizing Z with
  | nil =>
    have e := Option.some.inj (show some (integer 0) = some Z from hp)
    rw [←e]
    simpa using holds_integer 0
  | cons q qs ih =>
    unfold weightSumBoxes at hp
    cases hx : weightWeightedNode B W q with
    | none => simp [hx] at hp
    | some X =>
      cases hy : weightSumBoxes B W qs with
      | none => simp [hx,hy] at hp
      | some Y =>
        rw [hx,hy] at hp
        change some (X.add Y) = some Z at hp
        rw [←Option.some.inj hp,List.map_cons,List.sum_cons]
        exact holds_add (weightWeightedNode_sound q hB hW hx) (ih hy)

private theorem weight_sum_flatten {A B : Type} (s : List A) (f : A → List B) (g : B → ℝ) :
    ((s.flatMap f).map g).sum = (s.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [List.flatMap_cons,List.sum_append,ih]

theorem weight_composite_sound {n : ℕ} {B W : DyadicBox} {b w : ℝ}
    (rows : Fin n → DyadicBox)
    (hB : B.Holds b) (hW : W.Holds w)
    (hR : ∀ j, weightSumBoxes B W (obsTile j) = some (rows j)) :
    (addBoxes rows (List.finRange n)).Holds (compositePanelRule 0 10 n (entropyWeightDensity b w)) := by
  rw [compositePanelRule_eq_sum,←quadNodes_sum,quadNodes_partition,weight_sum_flatten]
  exact addBoxes_sound _ (fun j _ ↦ weightSumBoxes_sound hB hW (hR j))

#print axioms weight_composite_sound
end MathProofs.SequentialRobustLearning
