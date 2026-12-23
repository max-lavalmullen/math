import MathProofs.ThreeWiseFour.BoxAffine
import MathProofs.ThreeWiseFour.BoxGrid

namespace MathProofs.ConcaveCoverage.Box
open scoped BigOperators
open Finset
noncomputable section
abbrev RV := I → ℝ

def realProduct (v : Ray) (x : RV) : ℝ :=
  ∑ j : M, (v j : ℝ) * productCell (b j) x

def realPenalty (k : Option M) (x : RV) : ℝ :=
  match k with
  | none => 0
  | some j => productCell (b j) x

def realPlane (z : Plane) (x : RV) : ℝ :=
  (z 0 : ℝ) + ∑ i : I, (z (Fin.ofNat _ (i.val + 1)) : ℝ) * x i

def asReal (x : IV) : RV := fun i => (x i : ℝ)/64

theorem product_scale (j : M) (x : IV) :
    (fullCell j x : ℝ) = (64:ℝ)^4 * productCell (b j) (asReal x) := by
  simp only [fullCell, Int.cast_prod, productCell]
  change (∏ i : I, (↑(if b j i then x i else 64 - x i) : ℝ)) =
    (64:ℝ)^Fintype.card I * ∏ i : I, if b j i then asReal x i else 1-asReal x i
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : b j i <;> simp [h, asReal] <;> ring

theorem total_scale (v : Ray) (x : IV) :
    (totalProduct v x : ℝ) = (64:ℝ)^4 * realProduct v (asReal x) := by
  simp only [totalProduct, Int.cast_sum, Int.cast_mul, product_scale, realProduct, mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem penalty_scale (k : Option M) (x : IV) :
    (penalty k x : ℝ) = (64:ℝ)^4 * realPenalty k (asReal x) := by
  cases k <;> simp [penalty, realPenalty, product_scale]

theorem plane_scale (z : Plane) (x : IV) :
    (dualNumerator z x : ℝ) = 64 * realPlane z (asReal x) := by
  simp only [dualNumerator, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
    realPlane, mul_add, mul_sum, asReal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem corner_cast {v : Ray} {z : Plane} {k : Option M} {x : IV}
    (h : cornerValid v z k x) :
    0 ≤ 16*(z 5 : ℝ)*(realProduct v (asReal x)-realPenalty k (asReal x)) -
      11*realPlane z (asReal x) := by
  have hh : (11:ℝ)*64^3*(dualNumerator z x : ℝ) ≤
    16*(z 5 : ℝ)*((totalProduct v x : ℝ)-(penalty k x : ℝ)) := by
    exact_mod_cast h
  rw [total_scale, penalty_scale, plane_scale] at hh
  have h' : 0 ≤ (64:ℝ)^4 *
      (16*(z 5 : ℝ)*(realProduct v (asReal x)-realPenalty k (asReal x)) -
      11*realPlane z (asReal x)) := by nlinarith only [hh]
  exact nonneg_of_mul_nonneg_right h' (by positivity)

theorem corners_exhaust (t : I → Bool) : ∃ j : M, ∀ i : I, b j i = t i := by
  have h : ∀ t : I → Bool, ∃ j : M, ∀ i : I, b j i = t i := by decide +kernel
  exact h t

theorem leaf_real {v : Ray} {lo hi : IV} {k : Option M} {z : Plane}
    (h : leafValid v lo hi k z) (x : RV)
    (hx : ∀ i, asReal lo i ≤ x i ∧ x i ≤ asReal hi i) :
    11 * realPlane z x ≤ 16 * (z 5 : ℝ) * (realProduct v x - realPenalty k x) := by
  let F := fun x : RV => (16*(z 5 : ℝ))*(realProduct v x-realPenalty k x)-11*realPlane z x
  have hprod : AffineInEach (realProduct v) :=
    affine_sum univ _ fun j _ => (affine_productCell (b j)).smul (v j : ℝ)
  have hpen : AffineInEach (realPenalty k) := by
    cases k with
    | none => exact affine_const 0
    | some j => exact affine_productCell (b j)
  have hplane : AffineInEach (realPlane z) :=
    (affine_const _).add (affine_sum univ _ fun j _ => (affine_coordinate j).smul _)
  have hF : AffineInEach F := ((hprod.sub hpen).smul _).sub (hplane.smul 11)
  have q : 0 ≤ F x := nonneg_box hF _ _ _ hx (by
    intro y hy
    classical
    obtain ⟨j,hj⟩ := corners_exhaust (fun i => decide (y i = asReal hi i))
    have hyj : y = asReal (probe lo hi j) := by
      funext i
      have hi' := hj i
      change y i = (↑(if b j i then hi i else lo i) : ℝ)/64
      rw [hi']
      by_cases ey : y i = asReal hi i
      · rw [if_pos (by simp [ey])]
        exact ey
      · have el := (hy i).resolve_right ey
        rw [if_neg (by simp [ey])]
        exact el
    rw [hyj]
    exact corner_cast (h.2.2 j))
  exact sub_nonneg.mp q

#print axioms corners_exhaust
#print axioms leaf_real
end
end MathProofs.ConcaveCoverage.Box
