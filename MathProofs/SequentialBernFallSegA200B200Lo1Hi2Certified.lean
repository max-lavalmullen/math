import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group00
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group01
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group02
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group03
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group04
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group05
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group06
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group07
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group08
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group09
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group10
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group11
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group12
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group13
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group14
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group15
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group16
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group17
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group18
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group19
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group20
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group21
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group22
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group23
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group24
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group25
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group26
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group27
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group28
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group29
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group30
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group31
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group32
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group33
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group34
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group35
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group36
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group37
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group38
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group39
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group40
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group41
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group42
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group43
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group44
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group45
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group46
import MathProofs.SequentialBernFallSegA200B200Lo1Hi2Group47

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 96) : row j = some (R j) := by
  have h (k : Fin 96) : row k = some (R k) := by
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
    · exact row036
    · exact row037
    · exact row038
    · exact row039
    · exact row040
    · exact row041
    · exact row042
    · exact row043
    · exact row044
    · exact row045
    · exact row046
    · exact row047
    · exact row048
    · exact row049
    · exact row050
    · exact row051
    · exact row052
    · exact row053
    · exact row054
    · exact row055
    · exact row056
    · exact row057
    · exact row058
    · exact row059
    · exact row060
    · exact row061
    · exact row062
    · exact row063
    · exact row064
    · exact row065
    · exact row066
    · exact row067
    · exact row068
    · exact row069
    · exact row070
    · exact row071
    · exact row072
    · exact row073
    · exact row074
    · exact row075
    · exact row076
    · exact row077
    · exact row078
    · exact row079
    · exact row080
    · exact row081
    · exact row082
    · exact row083
    · exact row084
    · exact row085
    · exact row086
    · exact row087
    · exact row088
    · exact row089
    · exact row090
    · exact row091
    · exact row092
    · exact row093
    · exact row094
    · exact row095
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 96,(R j).hi) = (-50032950164697010474208654767824189842526:ℤ) := by
  decide +kernel

theorem segment_certified {a b w : ℝ}
    (ha : a ∈ Icc ((200:ℝ)/1000) (200/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (∫ u in (0:ℝ)..1, ∫ z in (1:ℝ)..(2:ℝ),
      variableSign false (realAppendixKernel 1 a b w u z)) ≤ (-8338825027449501745701442461304031640421:ℝ)/261336857795280739939871698507597986398208 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 200 1000 (by decide))
    (holds_ratio 200 1000 (by decide))
      (by simpa only [Int.cast_ofNat,Int.cast_zero] using ha.1)
      (by simpa only [Int.cast_ofNat,Int.cast_zero] using ha.2)
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have h := bernSegmentGrid_upper 1 false
    (eval := expLattice 256 lattice256Literal.eval)
    (fun hx he ↦ expLattice256_box_sound lattice256Literal_valid hx he)
    R (L := 1) (Z := 2) (n := 96) (m := 48) (by decide) (by decide)
    hA hB hW ha0 hb0 hw1 (by norm_num) (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  norm_num [panelStep,scale] at h ⊢
  exact h

#print axioms segment_certified

end MathProofs.SequentialRobustLearning.BernFallSegA200B200Lo1Hi2
