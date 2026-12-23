import MathProofs.OrderValueSpread

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

theorem cap_eq_min {n : ℕ} (X : Law n) (t : ℝ) :
    cap X t=∑ i, X.p i * min (X.x i) t := by
  have J := sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ =>
    show X.p i*(min (X.x i) t + max (X.x i) t)=X.p i*(X.x i+t) by
      rw [min_add_max])
  simp only [mul_add,sum_add_distrib,←sum_mul,X.mass,one_mul] at J
  unfold cap mu stop
  linarith only [J]

theorem cap_concave {n : ℕ} (X : Law n) (a b θ : ℝ)
    (hθ : 0≤θ) (hθ' : θ≤1) :
    θ*cap X a+(1-θ)*cap X b≤cap X (θ*a+(1-θ)*b) := by
  have h := sub_nonneg.mpr hθ'
  have Q (i : Fin n) : θ*min (X.x i) a+(1-θ)*min (X.x i) b≤
      min (X.x i) (θ*a+(1-θ)*b) := by
    refine le_min ?_ ?_
    · linarith only [mul_le_mul_of_nonneg_left (min_le_left (X.x i) a) hθ,
        mul_le_mul_of_nonneg_left (min_le_left (X.x i) b) h]
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right (X.x i) a) hθ)
        (mul_le_mul_of_nonneg_left (min_le_right (X.x i) b) h)
  have H := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_left (Q i) (X.pp i)
  simp only [mul_add,mul_left_comm,sum_add_distrib,←mul_sum] at H
  simpa only [cap_eq_min] using H

theorem cap_divided_difference {n : ℕ} (X : Law n) (a b c : ℝ)
    (hab : a≤b) (hbc : b≤c) :
    (b-a)*(cap X c-cap X b)≤(c-b)*(cap X b-cap X a) := by
  by_cases h : a=c
  · have hb : a=b := le_antisymm hab (h ▸ hbc)
    simp [←hb,←h]
  have hc : 0<c-a := sub_pos.mpr (lt_of_le_of_ne (hab.trans hbc) h)
  let θ := (c-b)/(c-a)
  have H := cap_concave X a c θ
    (div_nonneg (sub_nonneg.mpr hbc) hc.le)
    ((div_le_one hc).2 (by linarith only [hab]))
  have K : θ*a+(1-θ)*c=b := by
    dsimp [θ]
    field_simp
    <;> ring
  rw [K] at H
  dsimp [θ] at H
  field_simp [hc.ne'] at H
  nlinarith only [(div_le_iff₀ hc).mp H]

#print axioms cap_divided_difference
end
end OrderValue
