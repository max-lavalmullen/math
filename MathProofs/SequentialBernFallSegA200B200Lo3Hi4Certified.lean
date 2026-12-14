import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group00
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group01
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group02
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group03
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group04
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group05
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group06
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group07
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group08
import MathProofs.SequentialBernFallSegA200B200Lo3Hi4Group09

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo3Hi4
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 20) : row j = some (R j) := by
  have h (k : Fin 20) : row k = some (R k) := by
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
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 20,(R j).hi) = (-61637846968527856339147716569881824373:ℤ) := by
  decide +kernel

theorem segment_certified {a b w : ℝ}
    (ha : a ∈ Icc ((200:ℝ)/1000) (200/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (∫ u in (0:ℝ)..1, ∫ z in (3:ℝ)..(4:ℝ),
      variableSign false (realAppendixKernel 1 a b w u z)) ≤ (-61637846968527856339147716569881824373:ℝ)/81667768061025231231209905783624370749440 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 200 1000 (by decide))
    (holds_ratio 200 1000 (by decide))
      (by simpa only [Int.cast_ofNat,Int.cast_zero] using ha.1)
      (by simpa only [Int.cast_ofNat,Int.cast_zero] using ha.2)
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have h := bernSegmentGrid_upper 1 false
    (eval := expLattice 256 lattice256Literal.eval)
    (fun hx he ↦ expLattice256_box_sound lattice256Literal_valid hx he)
    R (L := 3) (Z := 4) (n := 20) (m := 12) (by decide) (by decide)
    hA hB hW ha0 hb0 hw1 (by norm_num) (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  norm_num [panelStep,scale] at h ⊢
  exact h

#print axioms segment_certified

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo3Hi4
