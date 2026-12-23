import MathProofs.SequentialLongCurvatureReplayW44
import MathProofs.SequentialHybridScalarMarginsW41
import MathProofs.SequentialObsCacheN9W40Certified
open Set
namespace MathProofs.SequentialRobustLearning
open DyadicBox
noncomputable section

theorem original_curvature_from_long_scalars_w44
    {a l r b w H P : ℝ} {A B W : DyadicBox}
    (hl : 0 < l) (ha : a ∈ Icc l r) (haM : |a| ≤ 27/10)
    (hb : b ∈ Icc 0 (9/4)) (hw : w ∈ Ioo 0 1)
    (hA : A.Holds a) (hB : B.Holds b) (hW : W.Holds w)
    (hH : oracleH l ≤ H) (hP : P ≤ oracleSlopePrefix l)
    (K R : LongCurvTimeW44 → DyadicBox) (mask : LongCurvTimeW44 → ℕ)
    (hk : ∀ p, longCurvCoeffW44 B W p = some (K p))
    (hR : ∀ p, longCurvHybridRowW44 B W (K p) (fixedAffineDataW43 A B (longCurvTimeBoxW44 p))
      ObsCacheN9W40.table (longCurvChooseW44 (mask p)) p = some (R p))
    (hC : 2*H-3*P/r^4-(∑ q, (R q).lower)+475/10^9 < -(527:ℝ)/10^5) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 :=
  (actual_curvature_upper_of_long_rule_w44 hl ha haM hb hw hH hP
    (longCurvHybrid_from_rows_w44 hA hB hW hw ObsCacheN9W40.table
      (fun p q ↦ longCurvChooseW44 (mask p) q) K R ObsCacheN9W40.all_cached hk hR)).trans_lt hC

#print axioms original_curvature_from_long_scalars_w44
end
end MathProofs.SequentialRobustLearning
