import MathProofs.OrderValueSharpGlobal.Core.FlexiblePolicy
import MathProofs.OrderValueSharpGlobal.Core.QuantitativeMargin

namespace SharpIntervals
open OrderValue OrderValueDyadic
noncomputable section

theorem stabilityScore_ge_cap_flexible {n m l : ℕ} (X : Law n) (Y : Law m) (Z : Law l)
    (hab : mu X ≤ mu Y) (hb : mu Y ≤ 1) :
    cap X 1 ≤ stabilityScore X Y Z := by
  let a := mu X
  let b := mu Y
  have a0 : 0≤a := mu_nonneg X
  have b0 : 0≤b := mu_nonneg Y
  have wy := cap_divided_difference X 0 b 1 b0 hb
  rw [cap_at_zero] at wy
  simp only [sub_zero] at wy
  have W : 0 ≤ cap X b-b*cap X 1 := by nlinarith only [wy]
  have Z0 : 0 ≤ a-cap Z a := sub_nonneg.mpr (cap_bounds Z a a0).2.2
  have Y0 : 0 ≤ a-cap Y a := sub_nonneg.mpr (cap_bounds Y a a0).2.2
  have D : 0 ≤ b-cap Z b-(b/a)*(a-cap Z a) := by
    rcases eq_or_lt_of_le a0 with h|h
    · rw [←h, div_zero, zero_mul, sub_zero]
      exact sub_nonneg.mpr (cap_bounds Z b b0).2.2
    · exact (sharp_cap_coordinates X Z h hab hb).2
  unfold stabilityScore
  dsimp only
  linarith only [W,Y0,Z0,D,sq_nonneg (a-optimalA)]

theorem normalized_stability_additive_of_mixed_cover_flexible {n m l : ℕ}
    (X : Law n) (Y : Law m) (Z : Law l)
    (hab : mu X ≤ mu Y) (hbc : mu Y ≤ mu Z) (hc : mu Z = 1)
    (root : FlexibleCoverBox unit) :
    (4/(4+exactK))*R3 X Y Z +
      (((1:ℝ)/2^40)*stabilityScore X Y Z)/(12+3*exactK) ≤ H3 X Y Z := by
  have g := ordered_normalized_flexible_stability X Y Z hab hbc hc (flexible_cover_to_unit root)
  unfold stabilityConclusion at g
  apply additive_retention_of_margin exactK_nonneg
  linarith only [g, show exactK*(3*H3 X Y Z) = 3*exactK*H3 X Y Z by ring]

theorem normalized_sharp_of_mixed_cover_flexible {n m l : ℕ}
    (X : Law n) (Y : Law m) (Z : Law l)
    (hab : mu X ≤ mu Y) (hbc : mu Y ≤ mu Z) (hc : mu Z = 1)
    (root : FlexibleCoverBox unit) :
    (4/(4+exactK))*R3 X Y Z ≤ H3 X Y Z := by
  have hS := (cap_bounds X 1 zero_le_one).1.trans (stabilityScore_ge_cap_flexible X Y Z hab (hbc.trans_eq hc))
  have hD : 0 ≤ (((1:ℝ)/2^40)*stabilityScore X Y Z)/(12+3*exactK) :=
    div_nonneg (mul_nonneg (by norm_num) hS) (by linarith [exactK_nonneg])
  exact (le_add_of_nonneg_right hD).trans (normalized_stability_additive_of_mixed_cover_flexible X Y Z hab hbc hc root)

#print axioms stabilityScore_ge_cap_flexible
#print axioms normalized_stability_additive_of_mixed_cover_flexible
#print axioms normalized_sharp_of_mixed_cover_flexible
end
end SharpIntervals
