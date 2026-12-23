import MathProofs.SequentialDyadicShiftState
import MathProofs.SequentialDyadicNearZeroParams
import MathProofs.SequentialDyadicShortCertified
import MathProofs.SequentialDyadicShiftStateValues

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem sum_checked : (∑ j ∈ Finset.range 96, (R j).hi) = (19481402727523081161985268370239434386201:ℤ) := by decide +kernel
theorem state_cutoff_of_rows {b w : ℝ}
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000))
    (hR : ∀ j < 96, stateRow j = some (R j)) :
    saddleStateError (11/2) b w < (28:ℝ)/1000 := by
  obtain ⟨hB,hW,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hp : cutoffA.Holds ((11:ℝ)/2) := by
    simpa [cutoffA] using holds_ratio 11 2 (by decide)
  have h := shiftDarboux_state_upper (eval := expLattice 64 lattice64Literal.eval)
    (fun hx hE ↦ expLattice64_box_sound lattice64Literal_valid hx hE)
    R (by decide : 0 < 96) (by decide : 0 < 128) hp hB hW hb0 hw1 hR
  rw [NearZero.sumRowUppers_eq,sum_checked] at h
  refine h.trans_lt ?_
  norm_num [panelStep,scale]

theorem tail_excluded_of_state_rows {a b w : ℝ}
    (ha : 11/2 ≤ a)
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000))
    (hR : ∀ j < 96, stateRow j = some (R j)) :
    J a b w < J 0 b w := by
  obtain ⟨_,_,hb0,_,hw1⟩ := ShortLiterals.parameterBoxes hb hw
  have hC := state_cutoff_of_rows hb hw hR
  have hS := (J_le_saddleStateError a b w hw1).trans
    (saddleStateError_antitone ha hb0 hw1)
  exact (hS.trans_lt hC).trans
    ((by norm_num : (28:ℝ)/1000 < 285010/10^7).trans
      (ShortLiterals.zero_trial_risk_certified hb hw).1)

#print axioms state_cutoff_of_rows
#print axioms tail_excluded_of_state_rows

end MathProofs.SequentialRobustLearning.ShiftStateRows
