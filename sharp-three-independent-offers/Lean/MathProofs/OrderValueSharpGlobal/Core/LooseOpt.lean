import MathProofs.OrderValueSharpGlobal.Core.SharpActualRow
namespace OrderValue

/-- The looser absolute-value bound can be numerically sharper on boxes
because it shares the same deficit penalty. It is valid independently. -/
theorem first_two_loose {E V B t q d J s α : ℝ}
    (hs : 0 ≤ s) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (ht : 0 < t) (hq : 0 < q)
    (ha : J ≤ d*((B-E)/q)) (hb : J ≤ d*(E/t)) :
    let e := α-s
    let base := min (d*((B-E)/q)) (d*(E/t))-e*E
    let L := if 0 ≤ e ∧ e*t ≤ d then min base ((d-e*t)*B/(q+t)) else base
    J+s*|E-V|-α*(E+V) ≤ L-e*V := by
  dsimp only
  let e := α-s
  let base := min (d*((B-E)/q)) (d*(E/t))-e*E
  have abs_le_sum : |E-V| ≤ E+V := by
    apply abs_le.mpr
    constructor <;> linarith only [hE,hV]
  have h := mul_le_mul_of_nonneg_left abs_le_sum hs
  have base_le : J-e*E ≤ base := sub_le_sub_right (le_min ha hb) _
  by_cases hslope : 0 ≤ e ∧ e*t ≤ d
  · change _ ≤ (if 0 ≤ e ∧ e*t ≤ d then min base ((d-e*t)*B/(q+t)) else base)-e*V
    rw [if_pos hslope]
    have H := two_line_deficit_balance ht hq hslope.1 hslope.2 ha hb
    have T := le_min base_le H
    dsimp only [e] at T
    linarith only [T,h]
  · change _ ≤ (if 0 ≤ e ∧ e*t ≤ d then min base ((d-e*t)*B/(q+t)) else base)-e*V
    rw [if_neg hslope]
    dsimp only [e] at base_le
    linarith only [base_le,h]

#print axioms first_two_loose
end OrderValue
