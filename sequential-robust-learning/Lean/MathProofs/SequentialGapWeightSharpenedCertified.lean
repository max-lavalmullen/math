import MathProofs.SequentialGapWeightSharpenedRow00
import MathProofs.SequentialGapWeightSharpenedRow01
import MathProofs.SequentialGapWeightSharpenedRow02
import MathProofs.SequentialGapWeightSharpenedRow03
import MathProofs.SequentialGapWeightSharpenedRow04
import MathProofs.SequentialGapWeightSharpenedRow05
import MathProofs.SequentialGapWeightSharpenedRow06
import MathProofs.SequentialGapWeightSharpenedRow07
import MathProofs.SequentialGapWeightSharpenedRow08
import MathProofs.SequentialGapWeightSharpenedRow09
import MathProofs.SequentialGapWeightSharpenedRow10
import MathProofs.SequentialGapWeightSharpenedRow11
import MathProofs.SequentialGapWeightSharpenedRow12
import MathProofs.SequentialGapWeightSharpenedRow13
import MathProofs.SequentialGapWeightSharpenedRow14
import MathProofs.SequentialGapWeightSharpenedRow15

open scoped BigOperators
open Set
namespace MathProofs.SequentialRobustLearning.WeightSharpened
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000
open DyadicBox

private theorem sum_values : (∑ j ∈ Finset.range 16, value j) = 12539392514866319750367896558629997615243 := by
  have h : (List.ofFn fun j : Fin 16 ↦ value j).sum = 12539392514866319750367896558629997615243 := by decide +kernel
  rwa [List.sum_ofFn,Fin.sum_univ_eq_sum_range] at h

theorem checked_rows (j : ℕ) (hj : j < 16) : weightSharpGridRow B W 3 16 48 j = value j := by
  have h (i : Fin 16) : weightSharpGridRow B W 3 16 48 i = value i := by
    fin_cases i
    · exact row00
    · exact row01
    · exact row02
    · exact row03
    · exact row04
    · exact row05
    · exact row06
    · exact row07
    · exact row08
    · exact row09
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15

  exact h ⟨j,hj⟩

theorem gapWeight_uniformSecant_certified {b l r : ℝ}
    (hb : b ∈ Icc (2211/1000) (2212/1000))
    (hl : l ∈ Icc (47865/100000) (47877/100000))
    (hr : r ∈ Icc (47865/100000) (47877/100000)) (hlr : l < r) :
    (J b b r - J 0 b r) - (J b b l - J 0 b l) ≤ -(r-l)*((14:ℝ)/100) := by
  have hB : B.Holds b := holds_hull_between
    (by simpa using holds_ratio 2211 1000 (by norm_num))
    (by simpa using holds_ratio 2212 1000 (by norm_num)) hb.1 hb.2
  have hW (w : ℝ) (hw : w ∈ Ioo l r) : W.Holds w := holds_hull_between
    (by simpa using holds_ratio 47865 100000 (by norm_num))
    (by simpa using holds_ratio 47877 100000 (by norm_num))
    (hl.1.trans hw.1.le) (hw.2.le.trans hr.2)
  have hL : l ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hl.1],by linarith [hl.2]⟩
  have hR : r ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have h := gapWeight_secant_of_sharp_rows (Z := 3) (n := 16) (m := 48) (by decide)
    (by decide) (by decide) hB hW hL hR hlr value checked_rows
  have hCoeff : (14:ℝ)/100 ≤ (panelStep 0 1 16 * panelStep 0 3 48) *
      ((∑ j ∈ Finset.range 16, value j : ℤ) : ℝ)/(scale:ℝ) := by
    rw [sum_values]
    norm_num [panelStep,scale]
  exact (by simpa only [mul_assoc,mul_div_assoc] using h :
    (J b b r - J 0 b r) - (J b b l - J 0 b l) ≤
      -(r-l)*((panelStep 0 1 16 * panelStep 0 3 48) *
        ((∑ j ∈ Finset.range 16, value j : ℤ) : ℝ)/(scale:ℝ))).trans
    (mul_le_mul_of_nonpos_left hCoeff (neg_nonpos.mpr (sub_nonneg.mpr hlr.le)))

#print axioms checked_rows
#print axioms gapWeight_uniformSecant_certified
end MathProofs.SequentialRobustLearning.WeightSharpened
