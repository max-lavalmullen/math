import MathProofs.SequentialMiddleMixedHalfA1974B2070W51Part00
import MathProofs.SequentialMiddleMixedHalfA1974B2070W51Part03
import MathProofs.SequentialMiddleMixedHalfA1974B2070W51Part06
import MathProofs.SequentialMiddleMixedHalfA1974B2070W51Part09

open Set
namespace MathProofs.SequentialRobustLearning.MiddleMixedHalfA1974B2070W51
open DyadicBox
open MathProofs.SequentialRobustLearning.MiddleScalarA1974B2070W48
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem mixed_literal_sum :
    (∑ p : MiddleCurvTimeW48, (mixedBox p).lo) = (-10850965993033603667308329356985878281:ℤ) := by
  rw [sum_mixed_panels]
  let m : Fin 11 → ℤ := ![-373896266712589617540274636798902,-11590784268090278143748513740769358,-78892112276356409300997948364597690,-292012984302532491298954491340058731,-785556056363150786452117011914814727,-498849144225418750322464939656762908,-853369884200956766990785046569076552,-1273507385187704878820771159747714869,-1770847329156488163615009406366292669,-2308971929247055864935168992600019175,-2976994487539136687810771572048972700]
  have hm : mixedPanelSum = m := by
    funext j
    fin_cases j
    · exact panel00
    · exact panel01
    · exact panel02
    · exact panel03
    · exact panel04
    · exact panel05
    · exact panel06
    · exact panel07
    · exact panel08
    · exact panel09
    · exact panel10
  rw [hm]
  decide +kernel

theorem mixed_exact_cap :
    2*H-3*MidpointOracleA1974B2070W46.Pbound/(2070/1000:ℝ)^4-(∑ p, (mixedBox p).lower)+131520/10^9 < -(527:ℝ)/10^5 := by
  unfold H MidpointOracleA1974B2070W46.Pbound lower
  rw [←Finset.sum_div,←Int.cast_sum,mixed_literal_sum]
  norm_num [leftHBox,upper,scale]

def KeptRow (p : MiddleCurvTimeW48) : Prop :=
  ∃ K : DyadicBox, ∃ mask : ℕ,
    middleCurvCoeffW48 bBox wBox p = some K ∧
    middleCurvHybridRowW48 bBox wBox K (fixedAffineDataW43 aBox bBox (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some (stateBox p)

noncomputable section
theorem curvature_from_kept_rows {a b w : ℝ}
    (ha : a ∈ Icc (1974/1000:ℝ) (2070/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000))
    (hLeft : oracleShortBoxW39 (ratio 1974 1000) = some leftHBox)
    (hGrid : ∀ j < 12, oracleShortBoxW39 (ratio (MidpointOracleA1974B2070W46.node j) 1000) = some (MidpointOracleA1974B2070W46.HH j))
    (hKeep : ∀ p, E ≤ p.1.val → KeptRow p) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 := by
  have hw0 : w ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  have hb0 : b ∈ Icc (0:ℝ) (2212/1000) := ⟨by linarith only [hb.1],hb.2⟩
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
  have hbox : (∑ p : MiddleCurvTimeW48, (mixedBox p).lower) ≤ shiftFixedFirstQuadratureMiddleW48 a b w := by
    apply tensor_curvature_lower_of_mixed_rows_w51
    intro p
    by_cases h : p.1.val < E
    · rw [show mixedBox p = curvatureHalfTimeBoxW51 11 p by simp [mixedBox,h]]
      exact curvature_half_time_lower_w51 (by norm_num) hb0 hw0 (by linarith only [hw.2]) curvature_obs_mass_four_five_w51 p
    · obtain ⟨K,mask,hK,hR⟩ := hKeep p (Nat.le_of_not_gt h)
      rw [show mixedBox p = stateBox p by simp [mixedBox,h]]
      exact (middleCurvHybrid_row_sound_w48 hA hB hW hw0 p MiddleObsCacheN5W40.table
        (middleCurvChooseW48 mask) MiddleObsCacheN5W40.all_cached hK hR).1
  exact (actual_curvature_upper_of_normalized_middle_w48 (by norm_num) ha (by
    rw [abs_of_nonneg (by linarith only [ha.1])]; linarith only [ha.2])
    ⟨hb0.1,by linarith only [hb.2]⟩ hw0 Hh Hp hbox).trans_lt mixed_exact_cap

#print axioms mixed_exact_cap
#print axioms curvature_from_kept_rows
end
end MathProofs.SequentialRobustLearning.MiddleMixedHalfA1974B2070W51
