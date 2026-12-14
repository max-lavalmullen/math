import MathProofs.SequentialDyadicFastNearZeroCert0
import MathProofs.SequentialDyadicFastNearZeroCert1
import MathProofs.SequentialDyadicFastNearZeroCert2
import MathProofs.SequentialDyadicFastNearZeroCert3

namespace MathProofs.SequentialRobustLearning.NearZero
open Set

theorem gaussian_derivative_near_zero_neg_fast {a b w : ℝ}
    (ha : a ∈ Icc (0:ℝ) (1/5))
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    deriv (fun A ↦ J A b w) a < 0 := by
  obtain ⟨c,hc⟩ := strength_cover ha
  fin_cases c
  · exact firstDerivNeg_fastCell0 ha (by norm_num at hc ⊢; exact hc) hb hw
  · exact firstDerivNeg_fastCell1 ha (by norm_num at hc ⊢; exact hc) hb hw
  · exact firstDerivNeg_fastCell2 ha (by norm_num at hc ⊢; exact hc) hb hw
  · exact firstDerivNeg_fastCell3 ha (by norm_num at hc ⊢; exact hc) hb hw

#print axioms gaussian_derivative_near_zero_neg_fast
end MathProofs.SequentialRobustLearning.NearZero
