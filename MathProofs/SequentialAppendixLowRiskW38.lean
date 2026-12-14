import MathProofs.SequentialRiskShortA200B300Certified
import MathProofs.SequentialRiskShortA300B450Certified
import MathProofs.SequentialRiskShortA450B575Certified
import MathProofs.SequentialRiskShortA775B925Certified
import MathProofs.SequentialRiskShortA925B1050Certified
import MathProofs.SequentialVariableRiskSlab575775Certified

open Set MeasureTheory
open scoped BigOperators

namespace MathProofs.SequentialRobustLearning.RiskShortA200B300
open DyadicBox
theorem appendix_low_risk_w38 {a b w : ℝ}
    (ha : a ∈ Icc ((200:ℝ)/1000) (300/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (2651:ℝ)/10^5 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 200 1000 (by decide))
    (holds_ratio 300 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 0 false
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 7) (n := 16) (m := 48) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (1:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign,integratedSaddleJet_zero_eq_J a b w hw1] at h
  exact h.trans_lt (by norm_num [panelStep,scale])

end MathProofs.SequentialRobustLearning.RiskShortA200B300

namespace MathProofs.SequentialRobustLearning.RiskShortA300B450
open DyadicBox
theorem appendix_low_risk_w38 {a b w : ℝ}
    (ha : a ∈ Icc ((300:ℝ)/1000) (450/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (2651:ℝ)/10^5 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 300 1000 (by decide))
    (holds_ratio 450 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 0 false
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 7) (n := 12) (m := 32) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (1:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign,integratedSaddleJet_zero_eq_J a b w hw1] at h
  exact h.trans_lt (by norm_num [panelStep,scale])

end MathProofs.SequentialRobustLearning.RiskShortA300B450

namespace MathProofs.SequentialRobustLearning.RiskShortA450B575
open DyadicBox
theorem appendix_low_risk_w38 {a b w : ℝ}
    (ha : a ∈ Icc ((450:ℝ)/1000) (575/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (2651:ℝ)/10^5 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 450 1000 (by decide))
    (holds_ratio 575 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 0 false
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 7) (n := 10) (m := 24) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (1:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign,integratedSaddleJet_zero_eq_J a b w hw1] at h
  exact h.trans_lt (by norm_num [panelStep,scale])

end MathProofs.SequentialRobustLearning.RiskShortA450B575

namespace MathProofs.SequentialRobustLearning.RiskShortA775B925
open DyadicBox
theorem appendix_low_risk_w38 {a b w : ℝ}
    (ha : a ∈ Icc ((775:ℝ)/1000) (925/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (2651:ℝ)/10^5 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 775 1000 (by decide))
    (holds_ratio 925 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 0 false
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 7) (n := 14) (m := 40) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (1:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign,integratedSaddleJet_zero_eq_J a b w hw1] at h
  exact h.trans_lt (by norm_num [panelStep,scale])

end MathProofs.SequentialRobustLearning.RiskShortA775B925

namespace MathProofs.SequentialRobustLearning.RiskShortA925B1050
open DyadicBox
theorem appendix_low_risk_w38 {a b w : ℝ}
    (ha : a ∈ Icc ((925:ℝ)/1000) (1050/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (2651:ℝ)/10^5 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hA : boxA.Holds a := holds_hull_between (holds_ratio 925 1000 (by decide))
    (holds_ratio 1050 1000 (by decide)) ha.1 ha.2
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have haM : |a| ≤ 2 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := variableFactoredGrid_upper 0 false
    (eval := expLattice 64 lattice64Literal.eval)
    (fun hx he ↦ expLattice64_box_sound lattice64Literal_valid hx he)
    R (Z := 8) (n := 20) (m := 60) (by decide) (by decide) hA hB hW ha0 hb0 hw1
    (by norm_num : (2:ℝ) ∈ Icc 0 6) haM (by norm_num) checkedRows
  rw [NearZero.sumRowUppers_eq,checkedSum] at h
  simp only [variableSign,integratedSaddleJet_zero_eq_J a b w hw1] at h
  exact h.trans_lt (by norm_num [panelStep,scale])

end MathProofs.SequentialRobustLearning.RiskShortA925B1050

namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem appendix_low_risk_through_1050_w38 {a b w : ℝ}
    (ha : a ∈ Icc ((200:ℝ)/1000) (1050/1000))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < (2651:ℝ)/10^5 := by
  rcases le_total a (300/1000) with h₁ | h₁
  · exact RiskShortA200B300.appendix_low_risk_w38 ⟨ha.1,h₁⟩ hb hw
  rcases le_total a (450/1000) with h₂ | h₂
  · exact RiskShortA300B450.appendix_low_risk_w38 ⟨h₁,h₂⟩ hb hw
  rcases le_total a (575/1000) with h₃ | h₃
  · exact RiskShortA450B575.appendix_low_risk_w38 ⟨h₂,h₃⟩ hb hw
  rcases le_total a (775/1000) with h₄ | h₄
  · exact (VariableRiskSlab575775.risk_tight_certified ⟨h₃,h₄⟩ hb hw).trans (by norm_num)
  rcases le_total a (925/1000) with h₅ | h₅
  · exact RiskShortA775B925.appendix_low_risk_w38 ⟨h₄,h₅⟩ hb hw
  exact RiskShortA925B1050.appendix_low_risk_w38 ⟨h₅,ha.2⟩ hb hw

#print axioms appendix_low_risk_through_1050_w38
end
end MathProofs.SequentialRobustLearning
