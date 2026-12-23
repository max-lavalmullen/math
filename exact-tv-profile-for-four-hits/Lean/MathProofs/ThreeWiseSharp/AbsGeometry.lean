import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace ThreeWiseStability

theorem four_abs_root (u : Fin 4 → ℝ) :
    (∑ i, |u i|)/2 ≤ Real.sqrt (∑ i,(u i)^2) := by
  have hp : 0≤∑ i,(u i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hs : 0≤(∑ i, |u i|)/2 := div_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg _)) (by norm_num)
  have h1 := sq_nonneg (|u 0|-|u 1|)
  have h2 := sq_nonneg (|u 0|-|u 2|)
  have h3 := sq_nonneg (|u 0|-|u 3|)
  have h4 := sq_nonneg (|u 1|-|u 2|)
  have h5 := sq_nonneg (|u 1|-|u 3|)
  have h6 := sq_nonneg (|u 2|-|u 3|)
  have hsq : ((∑ i,|u i|)/2)^2 ≤ ∑ i,(u i)^2 := by
    rw [Fin.sum_univ_four,Fin.sum_univ_four]
    nlinarith only [h1,h2,h3,h4,h5,h6,sq_abs (u 0),sq_abs (u 1),sq_abs (u 2),sq_abs (u 3)]
  by_contra! hn
  have a : 0<(∑ i, |u i|)/2-Real.sqrt (∑ i,(u i)^2) := sub_pos.mpr hn
  have b : 0<(∑ i, |u i|)/2+Real.sqrt (∑ i,(u i)^2) := by
    linarith [Real.sqrt_nonneg (∑ i,(u i)^2)]
  have c := Real.sq_sqrt hp
  nlinarith only [hsq,c,mul_pos a b]

theorem sum_abs_shift_bound (x y : Fin 4 → ℝ) :
    (∑ i,|x i-1/4|)/2 ≤ (∑ i,|x i-y i|)/2+Real.sqrt (∑ i,(y i-1/4)^2) := by
  have h : ∑ i,|x i-1/4| ≤ ∑ i, (|x i-y i| + |y i-1/4|) := by
    apply Finset.sum_le_sum
    intro i _
    have hh : x i-1/4=(x i-y i)+(y i-1/4) := by ring
    rw [hh]
    exact abs_add_le _ _
  rw [Finset.sum_add_distrib] at h
  have hb := four_abs_root (fun i => y i-1/4)
  linarith only [h,hb]

#print axioms four_abs_root
#print axioms sum_abs_shift_bound
end ThreeWiseStability
