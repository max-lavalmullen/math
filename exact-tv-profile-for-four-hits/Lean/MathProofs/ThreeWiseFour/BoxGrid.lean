import Mathlib

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset

abbrev I := Fin 4
abbrev M := Fin 16
abbrev IV := I → ℤ
abbrev Ray := M → ℤ
abbrev Plane := Fin 6 → ℤ

def b (j : M) (i : I) : Bool := j.val.testBit (3 - i.val)
def probe (lo hi : IV) (c : M) : IV := fun i => if b c i then hi i else lo i
def fullCell (j : M) (x : IV) : ℤ := ∏ i : I, if b j i then x i else 64 - x i
def totalProduct (v : Ray) (x : IV) : ℤ := ∑ j : M, v j * fullCell j x
def dualNumerator (z : Plane) (x : IV) : ℤ := 64 * z 0 + ∑ i : I, z (Fin.ofNat _ (i.val + 1))*x i
def parityEven (j : M) : Bool := (univ.filter (fun i : I => b j i)).card % 2 == 0
def signedMass (v : Ray) : ℤ := ∑ j : M, if parityEven j then v j else -(v j)

def penalty (k : Option M) (x : IV) : ℤ := match k with
  | none => 0
  | some j => fullCell j x

def branchValid (v : Ray) (k : Option M) : Bool := match k with
  | none => signedMass v == -1
  | some j => (signedMass v == 1) && parityEven j

def planesValid (v : Ray) (z : Plane) : Prop :=
  0 < z 5 ∧ ∀ j : M, 64 * z 5 * v j ≤ dualNumerator z (probe (fun _ => 0) (fun _ => 64) j)

def cornerValid (v : Ray) (z : Plane) (k : Option M) (x : IV) : Prop :=
  11 * 64^3 * dualNumerator z x ≤ 16 * z 5 * (totalProduct v x - penalty k x)

def leafValid (v : Ray) (lo hi : IV) (k : Option M) (z : Plane) : Prop :=
  branchValid v k = true ∧ planesValid v z ∧
    ∀ j : M, cornerValid v z k (probe lo hi j)

instance (v : Ray) (z : Plane) : Decidable (planesValid v z) := by
  unfold planesValid
  infer_instance

instance (v : Ray) (z : Plane) (k : Option M) (x : IV) :
    Decidable (cornerValid v z k x) := by
  unfold cornerValid
  infer_instance

instance (v : Ray) (lo hi : IV) (k : Option M) (z : Plane) :
    Decidable (leafValid v lo hi k z) := by
  unfold leafValid
  infer_instance

inductive GridTree where
  | leaf (k : Option M) (z : Plane)
  | split (i : I) (t : ℤ) (l r : GridTree)

def treeValid (v : Ray) (lo hi : IV) : GridTree → Prop
  | .leaf k z => leafValid v lo hi k z
  | .split i t l r => lo i ≤ t ∧ t ≤ hi i ∧
    treeValid v lo (Function.update hi i t) l ∧ treeValid v (Function.update lo i t) hi r

theorem tree_covers {v : Ray} {lo hi : IV} {tree : GridTree}
    (h : treeValid v lo hi tree) (x : I → ℝ)
    (hx : ∀ i, (lo i : ℝ)/64 ≤ x i ∧ x i ≤ (hi i : ℝ)/64) :
    ∃ a d : IV, ∃ k z, leafValid v a d k z ∧
      ∀ i, (a i : ℝ)/64 ≤ x i ∧ x i ≤ (d i : ℝ)/64 := by
  induction tree generalizing lo hi with
  | leaf k z => exact ⟨lo,hi,k,z,h,hx⟩
  | split j t l r ihl ihr =>
    rw [treeValid] at h
    by_cases ht : x j ≤ (t : ℝ)/64
    · apply ihl h.2.2.1
      intro i
      by_cases hi : i=j
      · subst i
        simpa using ⟨(hx j).1,ht⟩
      · simpa [Function.update_of_ne hi] using hx i
    · apply ihr h.2.2.2
      intro i
      by_cases hi : i=j
      · subst i
        simpa using ⟨le_of_not_ge ht,(hx j).2⟩
      · simpa [Function.update_of_ne hi] using hx i

#print axioms tree_covers
end MathProofs.ConcaveCoverage.Box
