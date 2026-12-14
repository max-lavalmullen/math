import MathProofs.SequentialRiskSegA3675B3950Lo4Hi10Group00
import MathProofs.SequentialRiskSegA3675B3950Lo4Hi10Group01
import MathProofs.SequentialRiskSegA3675B3950Lo4Hi10Group02
import MathProofs.SequentialRiskSegA3675B3950Lo4Hi10Group03

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskSegA3675B3950Lo4Hi10
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 8) : row j = some (R j) := by
  have h (k : Fin 8) : row k = some (R k) := by
    fin_cases k
    · exact row000
    · exact row001
    · exact row002
    · exact row003
    · exact row004
    · exact row005
    · exact row006
    · exact row007
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 8,(R j).hi) = (412516871155984172472796855961736289:ℤ) := by
  decide +kernel

theorem segment_certified {a b w : ℝ}
    (ha : a ∈ Icc ((3675:ℝ)/1000) (3950/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (∫ u in (0:ℝ)..1, ∫ z in (4:ℝ)..(10:ℝ),
      variableSign false (realAppendixKernel 0 a b w u z)) ≤ (412516871155984172472796855961736289:ℝ)/5444517870735015415413993718908291383296 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 3675 1000 (by decide))
    (holds_ratio 3950 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have h := segmentSharedGrid_upper 0 false
    (eval := expLattice 256 lattice256Literal.eval)
    (fun hx he ↦ expLattice256_box_sound lattice256Literal_valid hx he)
    R (L := 4) (Z := 10) (n := 8) (m := 12) (by decide) (by decide)
    hA hB hW ha0 hb0 hw1 (by norm_num) (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  norm_num [panelStep,scale] at h ⊢
  exact h

#print axioms segment_certified

end MathProofs.SequentialRobustLearning.RiskSegA3675B3950Lo4Hi10
