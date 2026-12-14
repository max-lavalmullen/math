import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group00
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group01
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group02
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group03
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group04
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group05
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group06
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group07
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group08
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group09
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group10
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group11
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group12
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group13
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group14
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group15
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group16
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group17
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group18
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group19
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group20
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group21
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group22
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group23
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group24
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group25
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group26
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group27
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group28
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group29
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group30
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group31
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group32
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group33
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group34
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group35
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group36
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group37
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group38
import MathProofs.SequentialBernFallSegA2600B2700Lo2Hi3Group39

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 80) : row j = some (R j) := by
  have h (k : Fin 80) : row k = some (R k) := by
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
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 80,(R j).hi) = (432735224734784417377155034301664076105:ℤ) := by
  decide +kernel

theorem segment_certified {a b w : ℝ}
    (ha : a ∈ Icc ((2600:ℝ)/1000) (2700/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (∫ u in (0:ℝ)..1, ∫ z in (2:ℝ)..(3:ℝ),
      variableSign false (realAppendixKernel 1 a b w u z)) ≤ (86547044946956883475431006860332815221:ℝ)/65334214448820184984967924626899496599552 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 2600 1000 (by decide))
    (holds_ratio 2700 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have h := bernSegmentGrid_upper 1 false
    (eval := expLattice 256 lattice256Literal.eval)
    (fun hx he ↦ expLattice256_box_sound lattice256Literal_valid hx he)
    R (L := 2) (Z := 3) (n := 80) (m := 12) (by decide) (by decide)
    hA hB hW ha0 hb0 hw1 (by norm_num) (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  norm_num [panelStep,scale] at h ⊢
  exact h

#print axioms segment_certified

end MathProofs.SequentialRobustLearning.BernFallSegA2600B2700Lo2Hi3
