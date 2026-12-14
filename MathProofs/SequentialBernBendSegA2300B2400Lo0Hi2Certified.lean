import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group00
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group01
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group02
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group03
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group04
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group05
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group06
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group07
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group08
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group09
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group10
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group11
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group12
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group13
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group14
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group15
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group16
import MathProofs.SequentialBernBendSegA2300B2400Lo0Hi2Group17

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 36) : row j = some (R j) := by
  have h (k : Fin 36) : row k = some (R k) := by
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
    · exact row016
    · exact row017
    · exact row018
    · exact row019
    · exact row020
    · exact row021
    · exact row022
    · exact row023
    · exact row024
    · exact row025
    · exact row026
    · exact row027
    · exact row028
    · exact row029
    · exact row030
    · exact row031
    · exact row032
    · exact row033
    · exact row034
    · exact row035
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 36,(R j).hi) = (-378900760853734263744937227143511628298:ℤ) := by
  decide +kernel

theorem segment_certified {a b w : ℝ}
    (ha : a ∈ Icc ((2300:ℝ)/1000) (2400/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..(2:ℝ),
      variableSign false (realAppendixKernel 2 a b w u z)) ≤ (-189450380426867131872468613571755814149:ℝ)/147001982509845416216177830410523867348992 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 2300 1000 (by decide))
    (holds_ratio 2400 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have h := bernSegmentGrid_upper 2 false
    (eval := expLattice 256 lattice256Literal.eval)
    (fun hx he ↦ expLattice256_box_sound lattice256Literal_valid hx he)
    R (L := 0) (Z := 2) (n := 36) (m := 48) (by decide) (by decide)
    hA hB hW ha0 hb0 hw1 (by norm_num) (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  norm_num [panelStep,scale] at h ⊢
  exact h

#print axioms segment_certified

end MathProofs.SequentialRobustLearning.BernRiskShortA2300B2400
