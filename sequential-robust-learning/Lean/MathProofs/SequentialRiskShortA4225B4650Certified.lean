import MathProofs.SequentialRiskShortA4225B4650Group00
import MathProofs.SequentialRiskShortA4225B4650Group01
import MathProofs.SequentialRiskShortA4225B4650Group02
import MathProofs.SequentialRiskShortA4225B4650Group03
import MathProofs.SequentialRiskShortA4225B4650Group04
import MathProofs.SequentialRiskShortA4225B4650Group05
import MathProofs.SequentialRiskShortA4225B4650Group06
import MathProofs.SequentialRiskShortA4225B4650Group07
import MathProofs.SequentialRiskShortA4225B4650Group08
import MathProofs.SequentialRiskShortA4225B4650Group09
import MathProofs.SequentialRiskShortA4225B4650Group10
import MathProofs.SequentialRiskShortA4225B4650Group11
import MathProofs.SequentialRiskShortA4225B4650Group12
import MathProofs.SequentialRiskShortA4225B4650Group13
import MathProofs.SequentialRiskShortA4225B4650Group14
import MathProofs.SequentialRiskShortA4225B4650Group15
import MathProofs.SequentialRiskShortA4225B4650Group16
import MathProofs.SequentialRiskShortA4225B4650Group17
import MathProofs.SequentialRiskShortA4225B4650Group18
import MathProofs.SequentialRiskShortA4225B4650Group19

open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.RiskShortA4225B4650
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 40) : row j = some (R j) := by
  have h (k : Fin 40) : row k = some (R k) := by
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
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 40,(R j).hi) = (3949894899874247116790239118627093379291:ℤ) := by
  decide +kernel

theorem risk_certified {a b w : ℝ}
    (ha : a ∈ Icc ((4225:ℝ)/1000) (4650/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (27689:ℝ)/10^6 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 4225 1000 (by decide))
    (holds_ratio 4650 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 5 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 0 false
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 11) (n := 40) (m := 120) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (5:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign,integratedSaddleJet_zero_eq_J a b w hw1] at h
  exact h.trans_lt (by norm_num [panelStep,scale])

#print axioms risk_certified

end MathProofs.SequentialRobustLearning.RiskShortA4225B4650
