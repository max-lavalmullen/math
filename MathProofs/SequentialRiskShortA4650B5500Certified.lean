import MathProofs.SequentialRiskShortA4650B5500Group00
import MathProofs.SequentialRiskShortA4650B5500Group01
import MathProofs.SequentialRiskShortA4650B5500Group02
import MathProofs.SequentialRiskShortA4650B5500Group03
import MathProofs.SequentialRiskShortA4650B5500Group04
import MathProofs.SequentialRiskShortA4650B5500Group05
import MathProofs.SequentialRiskShortA4650B5500Group06
import MathProofs.SequentialRiskShortA4650B5500Group07
import MathProofs.SequentialRiskShortA4650B5500Group08
import MathProofs.SequentialRiskShortA4650B5500Group09
import MathProofs.SequentialRiskShortA4650B5500Group10
import MathProofs.SequentialRiskShortA4650B5500Group11
import MathProofs.SequentialRiskShortA4650B5500Group12
import MathProofs.SequentialRiskShortA4650B5500Group13
import MathProofs.SequentialRiskShortA4650B5500Group14
import MathProofs.SequentialRiskShortA4650B5500Group15

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4650B5500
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

theorem checkedSum : (∑ j ∈ Finset.range 32,(R j).hi) = (2387755085947893243804290883609136486916:ℤ) := by
  decide +kernel

theorem risk_certified {a b w : ℝ}
    (ha : a ∈ Icc ((4650:ℝ)/1000) (5500/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (27689:ℝ)/10^6 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 4650 1000 (by decide))
    (holds_ratio 5500 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 6 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 0 false
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 12) (n := 32) (m := 96) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (6:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign,integratedSaddleJet_zero_eq_J a b w hw1] at h
  exact h.trans_lt (by norm_num [panelStep,scale])

#print axioms risk_certified

end MathProofs.SequentialRobustLearning.RiskShortA4650B5500
