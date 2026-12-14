import MathProofs.SequentialRiseShortA1050B1150Group00
import MathProofs.SequentialRiseShortA1050B1150Group01
import MathProofs.SequentialRiseShortA1050B1150Group02
import MathProofs.SequentialRiseShortA1050B1150Group03
import MathProofs.SequentialRiseShortA1050B1150Group04
import MathProofs.SequentialRiseShortA1050B1150Group05
import MathProofs.SequentialRiseShortA1050B1150Group06
import MathProofs.SequentialRiseShortA1050B1150Group07
import MathProofs.SequentialRiseShortA1050B1150Group08
import MathProofs.SequentialRiseShortA1050B1150Group09

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA1050B1150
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

theorem checkedSum : (∑ j ∈ Finset.range 20,(R j).hi) = (-147106337016733211078439477459097200350:ℤ) := by
  decide +kernel

theorem jet_certified {a b w : ℝ}
    (ha : a ∈ Icc ((1050:ℝ)/1000) (1150/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    0 < integratedSaddleJet 1 a b w := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 1050 1000 (by decide))
    (holds_ratio 1150 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 2 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 1 true
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 8) (n := 20) (m := 96) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (2:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign] at h
  have H := h.trans_lt (show _ < 0 by norm_num [panelStep,scale]); exact neg_lt_zero.mp H

#print axioms jet_certified

end MathProofs.SequentialRobustLearning.RiskShortA1050B1150
