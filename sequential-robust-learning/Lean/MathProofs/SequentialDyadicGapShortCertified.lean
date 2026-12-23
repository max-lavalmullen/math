import MathProofs.SequentialDyadicGapShortAggregate
import MathProofs.SequentialDyadicGapShortRows00
import MathProofs.SequentialDyadicGapShortRows01
import MathProofs.SequentialDyadicGapShortRows02
import MathProofs.SequentialDyadicGapShortRows03
import MathProofs.SequentialDyadicGapShortRows04
import MathProofs.SequentialDyadicGapShortRows05
import MathProofs.SequentialDyadicGapShortRows06
import MathProofs.SequentialDyadicGapShortRows07
import MathProofs.SequentialDyadicGapShortRows08
import MathProofs.SequentialDyadicGapShortRows09
import MathProofs.SequentialDyadicGapShortRows10
import MathProofs.SequentialDyadicGapShortRows11
import MathProofs.SequentialDyadicGapShortRows12
import MathProofs.SequentialDyadicGapShortRows13
import MathProofs.SequentialDyadicGapShortRows14
import MathProofs.SequentialDyadicGapShortRows15

namespace MathProofs.SequentialRobustLearning.GapShortLiterals
open Set DyadicBox
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem firstEndpointRows (j : Fin 16) (a : Fin 20) :
    lookup.row C (j,offsetDecode a) (quadNodes 16) = get rowLiterals j a := by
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
  · exact checkedRows15 a

theorem first_endpoint_gap_certified :
    (718:ℝ)/10^10 < J (2211/1000) (2211/1000) (4787015/10000000) -
      J 0 (2211/1000) (4787015/10000000) :=
  first_endpoint_gap_of_rows firstEndpointRows

#print axioms firstEndpointRows
#print axioms first_endpoint_gap_certified
end MathProofs.SequentialRobustLearning.GapShortLiterals
