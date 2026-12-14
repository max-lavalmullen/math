import MathProofs.SequentialDyadicFastDarboux
import MathProofs.SequentialDyadicLattice64Literal
import MathProofs.SequentialDyadicNearZeroParams

namespace MathProofs.SequentialRobustLearning.NearZero
open Set DyadicBox
open scoped BigOperators

def fastRow (c j : ℕ) : Option DyadicBox :=
  fastFirstRow (expLattice 64 lattice64Literal.eval)
    (strengthBox c) ShortLiterals.B ShortLiterals.W 20 70 j

theorem slope_neg_of_fastRows {a b w : ℝ} {c : ℕ}
    (ha : a ∈ Icc (0:ℝ) (1/5))
    (hc : a ∈ Icc ((c:ℝ)/20) (((c:ℝ)+1)/20))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000))
    (R : ℕ → DyadicBox)
    (hR : ∀ j < 20, fastRow c j = some (R j))
    (hM : (panelStep 0 1 20 * panelStep 0 14 70) *
      (∑ j ∈ Finset.range 20, (R j).upper) + (72820:ℝ)/10^13 < 0) :
    deriv (fun A ↦ J A b w) a < 0 := by
  obtain ⟨hB,hW,hb0,hb',hw'⟩ := ShortLiterals.parameterBoxes hb hw
  have ha0 := ha.1
  have ha' : |a| ≤ 11/2 := by rw [abs_of_nonneg ha0]; exact ha.2.trans (by norm_num)
  have h := fastDarboux_jet_upper (eval := expLattice 64 lattice64Literal.eval)
    (fun hx hE ↦ expLattice64_box_sound lattice64Literal_valid hx hE)
    R (by decide : 0 < 20) (by decide : 0 < 70)
    (strengthBox_sound hc) hB hW ha0 hb0 ha' hb' hw' hR
  rw [(hasDerivAt_J_eval a b w hw').deriv]
  exact h.trans_lt hM

#print axioms slope_neg_of_fastRows
end MathProofs.SequentialRobustLearning.NearZero
