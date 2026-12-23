import MathProofs.SequentialDyadicShortAggregate
import MathProofs.SequentialDyadicShortRows00
import MathProofs.SequentialDyadicShortRows01
import MathProofs.SequentialDyadicShortRows02
import MathProofs.SequentialDyadicShortRows03
import MathProofs.SequentialDyadicShortRows04
import MathProofs.SequentialDyadicShortRows05
import MathProofs.SequentialDyadicShortRows06
import MathProofs.SequentialDyadicShortRows07
import MathProofs.SequentialDyadicShortRows08
import MathProofs.SequentialDyadicShortRows09
import MathProofs.SequentialDyadicShortRows10
import MathProofs.SequentialDyadicShortRows11
import MathProofs.SequentialDyadicShortRows12
import MathProofs.SequentialDyadicShortRows13
import MathProofs.SequentialDyadicShortRows14


/-! A kernel-replayed enclosure uniform over the paper's entire strength/weight rectangle. -/
namespace MathProofs.SequentialRobustLearning.ShortLiterals
open Set DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem checkedRows (j : Fin 15) (a : Fin 20) :
    lookup.row (j,offsetDecode a) (quadNodes 14) = get rowLiterals j a := by
  fin_cases j
  · exact checkedRows00 a
  · exact checkedRows01 a
  · exact checkedRows02 a
  · exact checkedRows03 a
  · exact checkedRows04 a
  · exact checkedRows05 a
  · exact checkedRows06 a
  · exact checkedRows07 a
  · exact checkedRows08 a
  · exact checkedRows09 a
  · exact checkedRows10 a
  · exact checkedRows11 a
  · exact checkedRows12 a
  · exact checkedRows13 a
  · exact checkedRows14 a



theorem rectangle_checked : lookup.rectangle = certifiedRectangle :=
  rectangle_of_checkedRows checkedRows

theorem zero_trial_risk_certified {b w : ℝ}
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    (285010:ℝ)/10^7 < J 0 b w ∧ J 0 b w < (285642:ℝ)/10^7 :=
  zero_trial_risk_of_checkedRows checkedRows hb hw

#print axioms rectangle_checked
#print axioms zero_trial_risk_certified
end MathProofs.SequentialRobustLearning.ShortLiterals
