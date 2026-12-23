import MathProofs.SequentialDyadicShortCertified
import MathProofs.SequentialVariableRiskSlab575775Group0
import MathProofs.SequentialVariableRiskSlab575775Group1
import MathProofs.SequentialVariableRiskSlab575775Group2
open Set MeasureTheory
open scoped BigOperators
namespace MathProofs.SequentialRobustLearning.VariableRiskSlab575775
open DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : ℕ) (hj : j < 12) : row j = some (R j) := by
  have h (k : Fin 12) : row k = some (R k) := by
    fin_cases k
    · exact row00
    · exact row01
    · exact row02
    · exact row03
    · exact row04
    · exact row05
    · exact row06
    · exact row07
    · exact row08
    · exact row09
    · exact row10
    · exact row11
  exact h ⟨j,hj⟩

theorem checkedSum : (∑ j ∈ Finset.range 12,(R j).hi) = (469692770476629365376132273103353850103:ℤ) := by
  decide +kernel

theorem risk_tight_certified {a b w : ℝ}
    (ha : a ∈ Icc ((575:ℝ)/1000) (775/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (25202:ℝ)/10^6 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 575 1000 (by decide))
    (holds_ratio 775 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 0 false
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 7) (n := 12) (m := 32) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (1:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign,if_false,integratedSaddleJet_zero_eq_J a b w hw1] at h
  exact h.trans_lt (by norm_num [panelStep,scale])

theorem risk_certified {a b w : ℝ}
    (ha : a ∈ Icc ((575:ℝ)/1000) (775/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (28:ℝ)/1000 :=
  (risk_tight_certified ha hb hw).trans (by norm_num)

theorem risk_separation_certified {a b w : ℝ}
    (ha : a ∈ Icc ((575:ℝ)/1000) (775/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w + (3299:ℝ)/10^6 < J 0 b w := by
  have h := risk_tight_certified ha hb hw
  have h0 := (ShortLiterals.zero_trial_risk_certified hb hw).1
  linarith only [h, h0]

#print axioms risk_tight_certified
#print axioms risk_certified
#print axioms risk_separation_certified

end MathProofs.SequentialRobustLearning.VariableRiskSlab575775
