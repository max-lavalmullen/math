import MathProofs.OrderValueBernsteinTape

namespace OrderValue

def pairPad (p q : Array ℤ) (j : Fin 4) : Array ℤ := if j = 0 then p else q

def PairFrontier (b : RationalBernsteinBox) (p q : Array ℤ) : Prop :=
  ArrayFrontierCover b (pairPad p q)

theorem pair_leaf_left {b : RationalBernsteinBox} {p q : Array ℤ}
    (h : cubeNonnegative p = true) : PairFrontier b p q := by
  unfold PairFrontier ArrayFrontierCover
  apply cover_tensor 0
  simpa [pairPad] using tensorOfArray_nonneg p h

theorem pair_leaf_right {b : RationalBernsteinBox} {p q : Array ℤ}
    (h : cubeNonnegative q = true) : PairFrontier b p q := by
  unfold PairFrontier ArrayFrontierCover
  apply cover_tensor 1
  simpa [pairPad] using tensorOfArray_nonneg q h

theorem pair_near {b : RationalBernsteinBox} {p q : Array ℤ}
    (hb : b.inside) (hn : b.near = true) : PairFrontier b p q :=
  b.near_sound hb hn

theorem pair_branch (axis : Fin 3) (right : Bool) (p q : Array ℤ) :
    (fun j => branchArray axis right (pairPad p q j)) =
      pairPad (branchArray axis right p) (branchArray axis right q) := by
  funext j
  by_cases h : j = 0 <;> simp [pairPad, h]

theorem pair_split (axis : Fin 3) (b : RationalBernsteinBox) (p q : Array ℤ)
    (L : PairFrontier (b.split axis false) (branchArray axis false p) (branchArray axis false q))
    (R : PairFrontier (b.split axis true) (branchArray axis true p) (branchArray axis true q)) :
    PairFrontier b p q := by
  unfold PairFrontier at *
  apply array_cover_split axis b (pairPad p q)
  · rwa [pair_branch]
  · rwa [pair_branch]

theorem pair_to_full {b : RationalBernsteinBox} {p q : Array ℤ}
    {t : Fin 4 → BernsteinTensor} (h : PairFrontier b p q)
    (hp : tensorOfArray p = t 0) (hq : tensorOfArray q = t 1) :
    BernsteinCover frontierAnalytic b.real t := by
  change BernsteinCover frontierAnalytic b.real (fun j => tensorOfArray (pairPad p q j)) at h
  intro x y z x0 x1 y0 y1 z0 z1
  rcases h x y z x0 x1 y0 y1 z0 z1 with A | ⟨j,J⟩
  · exact Or.inl A
  · right
    by_cases hj : j = 0
    · exact ⟨0, by simpa [pairPad, hj, hp] using J⟩
    · exact ⟨1, by simpa [pairPad, hj, hq] using J⟩

#print axioms pair_leaf_left
#print axioms pair_leaf_right
#print axioms pair_near
#print axioms pair_split
#print axioms pair_to_full
end OrderValue
