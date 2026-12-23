import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredConsequences
import MathProofs.OrderValueCapConcavity

namespace SharpIntervals
open OrderValue OrderValueDyadic
open scoped BigOperators
noncomputable section

theorem cap_pos_of_mean_pos_flexible {n : ℕ} (X : Law n) {t : ℝ} (ht : 0 < t) (hm : 0 < mu X) :
    0 < cap X t := by
  have he : ∃ i, 0 < X.p i * X.x i := by
    by_contra! h
    have H : mu X ≤ 0 := Finset.sum_nonpos fun i _ => h i
    exact (not_lt_of_ge H) hm
  obtain ⟨i,hi⟩ := he
  have hp : 0 < X.p i := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (X.xp i))) hi
  have hx : 0 < X.x i := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (X.pp i) h)) hi
  rw [cap_eq_min]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (X.pp j) (le_min (X.xp j) ht.le))
    ⟨i,Finset.mem_univ _,mul_pos hp (lt_min hx ht)⟩

theorem normalized_strict_positive_mean_of_mixed_cover_flexible {n m l : ℕ}
    (X : Law n) (Y : Law m) (Z : Law l)
    (ha : 0 < mu X) (hab : mu X ≤ mu Y) (hbc : mu Y ≤ mu Z) (hc : mu Z = 1)
    (root : FlexibleCoverBox unit) :
    (4/(4+exactK))*R3 X Y Z < H3 X Y Z := by
  have hS := (cap_pos_of_mean_pos_flexible X zero_lt_one ha).trans_le
    (stabilityScore_ge_cap_flexible X Y Z hab (hbc.trans_eq hc))
  have hD : 0 < (((1:ℝ)/2^40)*stabilityScore X Y Z)/(12+3*exactK) :=
    div_pos (mul_pos (by norm_num) hS) (by linarith [exactK_nonneg])
  have hT := normalized_stability_additive_of_mixed_cover_flexible X Y Z hab hbc hc root
  linarith only [hD,hT]

#print axioms cap_pos_of_mean_pos_flexible
#print axioms normalized_strict_positive_mean_of_mixed_cover_flexible
end
end SharpIntervals
