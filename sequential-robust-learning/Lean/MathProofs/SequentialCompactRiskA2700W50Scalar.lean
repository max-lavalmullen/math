import MathProofs.SequentialCompactRiskA2700W50ScalarPart00
import MathProofs.SequentialCompactRiskA2700W50ScalarPart04
import MathProofs.SequentialCompactRiskA2700W50ScalarPart08
import MathProofs.SequentialCompactRiskA2700W50ScalarPart12
import MathProofs.SequentialCompactRiskA2700W50ScalarPart16
import MathProofs.SequentialNarrowObsCacheN7W40Certified

open Set
namespace MathProofs.SequentialRobustLearning.CompactRiskA2700W50
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def A : DyadicBox := ratio 2700 1000
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)

theorem dyadic_sum : (∑ p : CompactRiskTimeW50, (row p).hi) = (9140636082526310729338221576274522873:ℤ) := by
  rw [sum_to_panels]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,total00,total01,total02,total03,total04,total05,total06,total07,total08,total09,total10,total11,total12,total13,total14,total15,total16]
  decide +kernel

theorem scalar_cap : (∑ p : CompactRiskTimeW50, (row p).upper)+144004/10^9 < (27689:ℝ)/10^6 := by
  unfold upper
  rw [←Finset.sum_div,←Int.cast_sum,dyadic_sum]
  norm_num [scale]

theorem anchor_from_rows {b w : ℝ}
    (hb : b ∈ Icc (2211/1000 : ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000 : ℝ) (47877/100000))
    (checked : ∀ p, ∃ K, compactRiskCoeffW50 B W p = some K ∧
      compactRiskRowW50 (shiftAffineDataW41 A B (compactRiskTimeBoxW50 p)) K
        NarrowObsCacheN7W40.table p = some (row p)) :
    J (2700/1000) b w < (27689:ℝ)/10^6 := by
  have hA : A.Holds (2700/1000:ℝ) := holds_ratio 2700 1000 (by decide)
  have hB : B.Holds b := holds_hull_between
    (holds_ratio 2211 1000 (by decide)) (holds_ratio 2212 1000 (by decide)) hb.1 hb.2
  have hW : W.Holds w := holds_hull_between
    (holds_ratio 47865 100000 (by decide)) (holds_ratio 47877 100000 (by decide)) hw.1 hw.2
  have hw0 : w ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  have h := shiftedRisk_upper_four_rule_w50 (a:=(2700:ℝ)/1000) (b:=b) (w:=w)
    (by norm_num [abs_of_nonneg]) (by rw [abs_of_nonneg (by linarith only [hb.1])]; linarith only [hb.2]) hw0
  choose K hK hR using checked
  have hq := compactRisk_from_rows_w50 hA hB hW hw0 (by norm_num)
    (by linarith only [hb.1]) NarrowObsCacheN7W40.table K row
    NarrowObsCacheN7W40.all_cached hK hR
  linarith only [h,hq,scalar_cap]

#print axioms scalar_cap
#print axioms anchor_from_rows
end MathProofs.SequentialRobustLearning.CompactRiskA2700W50
