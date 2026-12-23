import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group00
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group01
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group02
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group03
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group04
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group05
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group06
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group07
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group08
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group09
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group10
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group11
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group12
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group13
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group14
import MathProofs.SequentialBernBendSegA2000B2200Lo0Hi4Group15

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 32) : row j = some (R j) := by
  have h (k : Fin 32) : row k = some (R k) := by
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
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 32,(R j).hi) = (-175149407551713993274253590418428735505:ℤ) := by
  decide +kernel

theorem segment_certified {a b w : ℝ}
    (ha : a ∈ Icc ((2000:ℝ)/1000) (2200/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..(4:ℝ),
      variableSign false (realAppendixKernel 2 a b w u z)) ≤ (-25021343935959141896321941488346962215:ℝ)/32667107224410092492483962313449748299776 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 2000 1000 (by decide))
    (holds_ratio 2200 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have h := bernSegmentGrid_upper 2 false
    (eval := expLattice 256 lattice256Literal.eval)
    (fun hx he ↦ expLattice256_box_sound lattice256Literal_valid hx he)
    R (L := 0) (Z := 4) (n := 32) (m := 84) (by decide) (by decide)
    hA hB hW ha0 hb0 hw1 (by norm_num) (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  norm_num [panelStep,scale] at h ⊢
  exact h

#print axioms segment_certified

end MathProofs.SequentialRobustLearning.BernRiskShortA2000B2200
