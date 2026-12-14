import MathProofs.SequentialMiddleScalarA1974B2070W48MidpointState
import MathProofs.SequentialMidpointOracleA1974B2070W46
import MathProofs.SequentialMiddleNormalizedEnvelopeW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified

open Set
namespace MathProofs.SequentialRobustLearning.MiddleScalarA1974B2070W48
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

noncomputable section
def leftHBox : DyadicBox := ⟨7281344728217205362217940216312201043,7281344728218753224759904515723206446⟩
def H : ℝ := leftHBox.upper+52/10^9
def aBox : DyadicBox := (ratio 1974 1000).hull (ratio 2070 1000)
def bBox : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def wBox : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)

theorem state_scalar_sum : (∑ p : MiddleCurvTimeW48, (stateBox p).lo) = (-10031280330671924750254123965412494638:ℤ) :=
  state_sum_to_panels.trans statePanelAll

theorem midpoint_certified_cap :
    2*H-3*MidpointOracleA1974B2070W46.Pbound/(2070/1000:ℝ)^4-(∑ p, (stateBox p).lower)+131520/10^9 < -(527:ℝ)/10^5 := by
  unfold H MidpointOracleA1974B2070W46.Pbound lower
  rw [←Finset.sum_div,←Int.cast_sum,state_scalar_sum]
  norm_num [leftHBox,upper,scale]

theorem curvature_from_wide_rows {a b w : ℝ}
    (ha : a ∈ Icc (1974/1000:ℝ) (2070/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000))
    (hLeft : oracleShortBoxW39 (ratio 1974 1000) = some leftHBox)
    (hGrid : ∀ j < 12, oracleShortBoxW39 (ratio (MidpointOracleA1974B2070W46.node j) 1000) = some (MidpointOracleA1974B2070W46.HH j))
    (K : MiddleCurvTimeW48 → DyadicBox) (mask : MiddleCurvTimeW48 → ℕ)
    (hK : ∀ p, middleCurvCoeffW48 bBox wBox p = some (K p))
    (hR : ∀ p, middleCurvHybridRowW48 bBox wBox (K p)
      (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p)) MiddleObsCacheN5W40.table
      (middleCurvChooseW48 (mask p)) p = some (stateBox p)) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 := by
  have Hh : oracleH (1974/1000) ≤ H :=
    exact_oracle_H_upper_w39 (holds_ratio 1974 1000 (by decide))
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) hLeft
  have Hp := MidpointOracleA1974B2070W46.prefix_of_boxes hGrid
  have hA : aBox.Holds a := holds_hull_between (holds_ratio 1974 1000 (by decide))
    (holds_ratio 2070 1000 (by decide)) ha.1 ha.2
  have hB : bBox.Holds b := holds_hull_between (holds_ratio 2211 1000 (by decide))
    (holds_ratio 2212 1000 (by decide)) hb.1 hb.2
  have hW : wBox.Holds w := holds_hull_between (holds_ratio 47865 100000 (by decide))
    (holds_ratio 47877 100000 (by decide)) hw.1 hw.2
  have hbox := middleCurvHybrid_from_rows_w48 hA hB hW
    ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
    MiddleObsCacheN5W40.table (fun p q ↦ middleCurvChooseW48 (mask p) q)
    K stateBox MiddleObsCacheN5W40.all_cached hK hR
  exact (actual_curvature_upper_of_normalized_middle_w48 (by norm_num) ha (by
    rw [abs_of_nonneg (by linarith only [ha.1])]; linarith only [ha.2])
    ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
    ⟨by linarith only [hw.1],by linarith only [hw.2]⟩ Hh Hp hbox).trans_lt midpoint_certified_cap

#print axioms midpoint_certified_cap
#print axioms curvature_from_wide_rows
end
end MathProofs.SequentialRobustLearning.MiddleScalarA1974B2070W48
