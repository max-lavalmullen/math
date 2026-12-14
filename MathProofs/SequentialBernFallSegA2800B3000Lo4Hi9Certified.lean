import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Group00
import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Group01
import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Group02
import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Group03
import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Group04
import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Group05
import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Group06
import MathProofs.SequentialBernFallSegA2800B3000Lo4Hi9Group07

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo4Hi9
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 16) : row j = some (R j) := by
  have h (k : Fin 16) : row k = some (R k) := by
    fin_cases k
    · exact row000
    · exact row001
    · exact row002
    · exact row003
    · exact row004
    · exact row005
    · exact row006
    · exact row007
    · exact row008
    · exact row009
    · exact row010
    · exact row011
    · exact row012
    · exact row013
    · exact row014
    · exact row015
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 16,(R j).hi) = (198868290881049525959089740480192382:ℤ) := by
  decide +kernel

theorem segment_certified {a b w : ℝ}
    (ha : a ∈ Icc ((2800:ℝ)/1000) (3000/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (∫ u in (0:ℝ)..1, ∫ z in (4:ℝ)..(9:ℝ),
      variableSign false (realAppendixKernel 1 a b w u z)) ≤ (497170727202623814897724351200480955:ℝ)/32667107224410092492483962313449748299776 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 2800 1000 (by decide))
    (holds_ratio 3000 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have h := bernSegmentGrid_upper 1 false
    (eval := expLattice 256 lattice256Literal.eval)
    (fun hx he ↦ expLattice256_box_sound lattice256Literal_valid hx he)
    R (L := 4) (Z := 9) (n := 16) (m := 12) (by decide) (by decide)
    hA hB hW ha0 hb0 hw1 (by norm_num) (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  norm_num [panelStep,scale] at h ⊢
  exact h

#print axioms segment_certified

end MathProofs.SequentialRobustLearning.BernFallSegA2800B3000Lo4Hi9
