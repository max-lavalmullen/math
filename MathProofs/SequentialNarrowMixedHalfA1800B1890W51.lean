import MathProofs.SequentialNarrowMixedHalfA1800B1890W51Part00
import MathProofs.SequentialNarrowMixedHalfA1800B1890W51Part03
import MathProofs.SequentialNarrowMixedHalfA1800B1890W51Part06

open Set
namespace MathProofs.SequentialRobustLearning.NarrowMixedHalfA1800B1890W51
open DyadicBox
open MathProofs.SequentialRobustLearning.NarrowScalarA1800B1890W47
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

theorem mixed_literal_sum :
    (∑ p : NarrowCurvTimeW47, (mixedBox p).lo) = (-10294065124845623241465003353975870297:ℤ) := by
  rw [sum_mixed_panels]
  let m : Fin 9 → ℤ := ![-1019769473663047138723412259836710,-31612853683554461300425780054948328,-215171358942902946270639986825633300,-241964382956232043625178278864140020,-614580650736188296370363737365178312,-1169574536110985928976699049615303620,-1854891972274195321790442912362623896,-2625732262517900998083004886710764235,-3539517338150000197909525309917441876]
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
  rw [hm]
  decide +kernel

theorem mixed_exact_cap :
    2*H-3*MidpointOracleA1800B1890W46.Pbound/(1890/1000:ℝ)^4-(∑ p, (mixedBox p).lower)+402000/10^9 < -(527:ℝ)/10^5 := by
  unfold H MidpointOracleA1800B1890W46.Pbound lower
  rw [←Finset.sum_div,←Int.cast_sum,mixed_literal_sum]
  norm_num [leftHBox,upper,scale]

def KeptRow (p : NarrowCurvTimeW47) : Prop :=
  ∃ K : DyadicBox, ∃ mask : ℕ,
    narrowCurvCoeffW47 bBox wBox p = some K ∧
    narrowCurvHybridRowW47 bBox wBox K (fixedAffineDataW43 aBox bBox (narrowCurvTimeBoxW47 p))
      NarrowObsCacheN5W40.table (narrowCurvChooseW47 mask) p = some (stateBox p)

noncomputable section
theorem curvature_from_kept_rows {a b w : ℝ}
    (ha : a ∈ Icc (1800/1000:ℝ) (1890/1000))
    (hb : b ∈ Icc (2211/1000:ℝ) (2212/1000))
    (hw : w ∈ Icc (47865/100000:ℝ) (47877/100000))
    (hLeft : oracleShortBoxW39 (ratio 1800 1000) = some leftHBox)
    (hGrid : ∀ j < 3, oracleShortBoxW39 (ratio (MidpointOracleA1800B1890W46.node j) 1000) = some (MidpointOracleA1800B1890W46.HH j))
    (hKeep : ∀ p, E ≤ p.1.val → KeptRow p) :
    integratedSaddleJet 2 a b w < -(527:ℝ)/10^5 := by
  have hw0 : w ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  have hb0 : b ∈ Icc (0:ℝ) (2212/1000) := ⟨by linarith only [hb.1],hb.2⟩
  have Hh : oracleH (1800/1000) ≤ H :=
    exact_oracle_H_upper_w39 (holds_ratio 1800 1000 (by decide))
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) hLeft
  have Hp := MidpointOracleA1800B1890W46.prefix_of_boxes hGrid
  have hA : aBox.Holds a := holds_hull_between (holds_ratio 1800 1000 (by decide))
    (holds_ratio 1890 1000 (by decide)) ha.1 ha.2
  have hB : bBox.Holds b := holds_hull_between (holds_ratio 2211 1000 (by decide))
    (holds_ratio 2212 1000 (by decide)) hb.1 hb.2
  have hW : wBox.Holds w := holds_hull_between (holds_ratio 47865 100000 (by decide))
    (holds_ratio 47877 100000 (by decide)) hw.1 hw.2
  have hbox : (∑ p : NarrowCurvTimeW47, (mixedBox p).lower) ≤ shiftFixedFirstQuadratureNarrowW47 a b w := by
    apply tensor_curvature_lower_of_mixed_rows_w51
    intro p
    by_cases h : p.1.val < E
    · rw [show mixedBox p = curvatureHalfTimeBoxW51 9 p by simp [mixedBox,h]]
      exact curvature_half_time_lower_w51 (by norm_num) hb0 hw0 (by linarith only [hw.2]) curvature_obs_mass_four_five_w51 p
    · obtain ⟨K,mask,hK,hR⟩ := hKeep p (Nat.le_of_not_gt h)
      rw [show mixedBox p = stateBox p by simp [mixedBox,h]]
      exact (narrowCurvHybrid_row_sound_w47 hA hB hW hw0 p NarrowObsCacheN5W40.table
        (narrowCurvChooseW47 mask) NarrowObsCacheN5W40.all_cached hK hR).1
  exact (actual_curvature_upper_of_normalized_narrow_w47 (by norm_num) ha (by
    rw [abs_of_nonneg (by linarith only [ha.1])]; linarith only [ha.2])
    ⟨hb0.1,by linarith only [hb.2]⟩ hw0 Hh Hp hbox).trans_lt mixed_exact_cap

#print axioms mixed_exact_cap
#print axioms curvature_from_kept_rows
end
end MathProofs.SequentialRobustLearning.NarrowMixedHalfA1800B1890W51
