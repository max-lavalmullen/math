import MathProofs.SequentialHybridRowReplayW41
import MathProofs.SequentialOracleGridCertificateW39

open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section
set_option maxHeartbeats 1800000

def gridFourthIntW41 (j : ℕ) : ℤ := (((j+1:ℕ):ℤ)^4-(j:ℤ)^4)

theorem gridFourth_telescope_w41 (n : ℕ) :
    (∑ j ∈ Finset.range n, gridFourthIntW41 j) = (n:ℤ)^4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,gridFourthIntW41]
    simp

theorem oracle_grid_scalar_identity_w41 (n : ℕ) (s ε : ℝ) (D : ℕ → DyadicBox) :
    (∑ j ∈ Finset.range n, ((((j+1:ℕ):ℝ)*s)^4-((j:ℝ)*s)^4)/2*((D j).lower-ε)) =
      ((∑ j ∈ Finset.range n, gridFourthIntW41 j*(D j).lo : ℤ):ℝ) * s^4/(2*scale) -
        ε*((n:ℝ)*s)^4/2 := by
  have h (j : ℕ) :
      ((((j+1:ℕ):ℝ)*s)^4-((j:ℝ)*s)^4)/2*((D j).lower-ε) =
      ((((gridFourthIntW41 j*(D j).lo : ℤ):ℝ)/(scale:ℝ))-(gridFourthIntW41 j:ℝ)*ε)*(s^4/2) := by
    unfold gridFourthIntW41 lower
    push_cast
    ring
  simp_rw [h]
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_mul,
    ←Int.cast_sum,←Int.cast_sum,gridFourth_telescope_w41]
  push_cast
  ring

theorem original_curvature_from_hybrid_scalars_w41
    {a l r b w H P : ℝ} {A B W : DyadicBox}
    (hl : 0 < l) (ha : a ∈ Icc l r) (haM : |a| ≤ 11/2)
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hA : A.Holds a) (hB : B.Holds b) (hW : W.Holds w)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix l)
    (K R : ShiftFixedTimeW39 → DyadicBox) (mask : ShiftFixedTimeW39 → ℕ)
    (hk : ∀ p, shiftFixedFastKAtW40 B W p = some (K p))
    (hR : ∀ p, hybridRowW41 A B W (K p) p (mask p) = some (R p))
    (hC : 2*H-3*P/r^4-(∑ q, (R q).lower)+37/10^7 < -(527:ℝ)/10^5) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 :=
  (actual_curvature_upper_of_shifted_rule_w39 hl ha haM hb hw hH hP
    (hybridLower_from_rows_w41 hA hB hW hw K R mask hk hR)).trans_lt hC

#print axioms oracle_grid_scalar_identity_w41
#print axioms original_curvature_from_hybrid_scalars_w41
end
end MathProofs.SequentialRobustLearning
