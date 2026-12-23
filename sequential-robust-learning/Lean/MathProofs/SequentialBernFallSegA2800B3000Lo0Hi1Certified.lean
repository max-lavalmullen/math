import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group00
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group01
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group02
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group03
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group04
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group05
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group06
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group07
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group08
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group09
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group10
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group11
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group12
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group13
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group14
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group15
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group16
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group17
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group18
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group19
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group20
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group21
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group22
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group23
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group24
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group25
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group26
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group27
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group28
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group29
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group30
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group31
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group32
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group33
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group34
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group35
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group36
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group37
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group38
import MathProofs.SequentialBernFallSegA2800B3000Lo0Hi1Group39

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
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

theorem checkedSum : (∑ j ∈ Finset.range 80,(R j).hi) = (-1269567222570395149803563490002070553303:ℤ) := by
  decide +kernel

theorem segment_certified {a b w : ℝ}
    (ha : a ∈ Icc ((2800:ℝ)/1000) (3000/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..(1:ℝ),
      variableSign false (realAppendixKernel 1 a b w u z)) ≤ (-1269567222570395149803563490002070553303:ℝ)/980013216732302774774518869403492448993280 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 2800 1000 (by decide))
    (holds_ratio 3000 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have h := bernSegmentGrid_upper 1 false
    (eval := expLattice 256 lattice256Literal.eval)
    (fun hx he ↦ expLattice256_box_sound lattice256Literal_valid hx he)
    R (L := 0) (Z := 1) (n := 80) (m := 36) (by decide) (by decide)
    hA hB hW ha0 hb0 hw1 (by norm_num) (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  norm_num [panelStep,scale] at h ⊢
  exact h

#print axioms segment_certified

end MathProofs.SequentialRobustLearning.BernRiskShortA2800B3000
