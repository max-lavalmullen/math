import MathProofs.OrderValueExactEnvelope

namespace OrderValue
open scoped BigOperators
open Finset
noncomputable section

theorem cap_at_zero {n : ℕ} (X : Law n) : cap X 0 = 0 := by
  rw [cap_eq_min]
  exact sum_eq_zero (fun i _ => by rw [min_eq_right (X.xp i), mul_zero])

theorem tent_le_width {n : ℕ} (X : Law n) (l h : ℝ) (hlh : l≤h) :
    tentMean X l h ≤ h-l := by
  have Q (i : Fin n) : tent (X.x i) l h ≤ h-l := by
    have J := abs_sub_max_tent (X.x i) l h
    simpa only [tent, abs_of_nonpos (sub_nonpos.mpr hlh), neg_sub] using J
  rw [tentMean_eq]
  calc
    _ ≤ ∑ i, X.p i * (h-l) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Q i) (X.pp i)
    _ = _ := by rw [←sum_mul, X.mass, one_mul]

theorem coincident_cutoff {n : ℕ} (X : Law n) (u l h : ℝ)
    (hu : 0≤u) (hul : u≤l) (hlh : l≤h) :
    let mid := (l+h)/2
    let s := if u=0 then 1 else cap X u/u
    let E := mu X-cap X u
    tentMean X l h≤(h-l)*s ∧
    (mid-u)*tentMean X l h≤(h-l)*E ∧
    mid+max 0 (E-(mid-u)*s)≤stop X mid := by
  dsimp only
  have B := tent_cap_and_excess X u l h hu hul hlh
  have hm : u≤(l+h)/2 := by linarith only [hul,hlh]
  by_cases he : u=0
  · rw [if_pos he]
    rw [he, cap_at_zero]
    refine ⟨by simpa using tent_le_width X l h hlh, ?_, ?_⟩
    · simpa only [he, cap_at_zero] using B.2
    · rw [sub_zero,sub_zero,mul_one,add_max]
      exact max_le (by simpa using stop_ge_level X ((l+h)/2))
        (by simpa using stop_ge_mu X ((l+h)/2))
  · rw [if_neg he]
    refine ⟨?_, B.2, ?_⟩
    · have hp := lt_of_le_of_ne hu (Ne.symm he)
      apply le_of_mul_le_mul_left _ hp
      calc
        _ ≤ (h-l)*cap X u := B.1
        _ = _ := by field_simp
    · have hp := lt_of_le_of_ne hu (Ne.symm he)
      have C := cap_divided_difference X 0 u ((l+h)/2) hu hm
      simp only [cap_at_zero, sub_zero] at C
      have D : cap X ((l+h)/2)-cap X u ≤ ((l+h)/2-u)*(cap X u/u) := by
        apply le_of_mul_le_mul_left _ hp
        calc
          _ ≤ ((l+h)/2-u)*cap X u := C
          _ = _ := by field_simp <;> ring
      rw [add_max]
      refine max_le (by simpa using stop_ge_level X ((l+h)/2)) ?_
      change mu X+(l+h)/2-stop X ((l+h)/2)-cap X u ≤ ((l+h)/2-u)*(cap X u/u) at D
      linarith only [D]

#print axioms cap_at_zero
#print axioms tent_le_width
#print axioms coincident_cutoff
end
end OrderValue
