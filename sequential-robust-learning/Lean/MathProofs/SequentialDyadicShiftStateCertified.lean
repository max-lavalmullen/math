import MathProofs.SequentialDyadicShiftStateAggregate
import MathProofs.SequentialDyadicShiftStateGroup00
import MathProofs.SequentialDyadicShiftStateGroup01
import MathProofs.SequentialDyadicShiftStateGroup02
import MathProofs.SequentialDyadicShiftStateGroup03
import MathProofs.SequentialDyadicShiftStateGroup04
import MathProofs.SequentialDyadicShiftStateGroup05
import MathProofs.SequentialDyadicShiftStateGroup06
import MathProofs.SequentialDyadicShiftStateGroup07
import MathProofs.SequentialDyadicShiftStateGroup08
import MathProofs.SequentialDyadicShiftStateGroup09
import MathProofs.SequentialDyadicShiftStateGroup10
import MathProofs.SequentialDyadicShiftStateGroup11
import MathProofs.SequentialDyadicShiftStateGroup12
import MathProofs.SequentialDyadicShiftStateGroup13
import MathProofs.SequentialDyadicShiftStateGroup14
import MathProofs.SequentialDyadicShiftStateGroup15
import MathProofs.SequentialDyadicShiftStateGroup16
import MathProofs.SequentialDyadicShiftStateGroup17
import MathProofs.SequentialDyadicShiftStateGroup18
import MathProofs.SequentialDyadicShiftStateGroup19
import MathProofs.SequentialDyadicShiftStateGroup20
import MathProofs.SequentialDyadicShiftStateGroup21
import MathProofs.SequentialDyadicShiftStateGroup22
import MathProofs.SequentialDyadicShiftStateGroup23

namespace MathProofs.SequentialRobustLearning.ShiftStateRows
open Set DyadicBox
open scoped BigOperators
set_option maxRecDepth 40000
set_option maxHeartbeats 35000000

theorem rows_checked (j : ℕ) (hj : j < 96) : stateRow j = some (R j) := by
  have he (x : Fin 96) : stateRow x = some (R x) := by
    fin_cases x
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
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
    · exact row33
    · exact row34
    · exact row35
    · exact row36
    · exact row37
    · exact row38
    · exact row39
    · exact row40
    · exact row41
    · exact row42
    · exact row43
    · exact row44
    · exact row45
    · exact row46
    · exact row47
    · exact row48
    · exact row49
    · exact row50
    · exact row51
    · exact row52
    · exact row53
    · exact row54
    · exact row55
    · exact row56
    · exact row57
    · exact row58
    · exact row59
    · exact row60
    · exact row61
    · exact row62
    · exact row63
    · exact row64
    · exact row65
    · exact row66
    · exact row67
    · exact row68
    · exact row69
    · exact row70
    · exact row71
    · exact row72
    · exact row73
    · exact row74
    · exact row75
    · exact row76
    · exact row77
    · exact row78
    · exact row79
    · exact row80
    · exact row81
    · exact row82
    · exact row83
    · exact row84
    · exact row85
    · exact row86
    · exact row87
    · exact row88
    · exact row89
    · exact row90
    · exact row91
    · exact row92
    · exact row93
    · exact row94
    · exact row95

  exact he ⟨j,hj⟩

theorem state_cutoff_certified {b w : ℝ}
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    saddleStateError (11/2) b w < (28:ℝ)/1000 :=
  state_cutoff_of_rows hb hw rows_checked

theorem tail_excluded_certified {a b w : ℝ}
    (ha : 11/2 ≤ a)
    (hb : b ∈ Icc ((2211:ℝ)/1000) (2212/1000))
    (hw : w ∈ Icc ((47865:ℝ)/100000) (47877/100000)) :
    J a b w < J 0 b w :=
  tail_excluded_of_state_rows ha hb hw rows_checked

#print axioms state_cutoff_certified
#print axioms tail_excluded_certified

end MathProofs.SequentialRobustLearning.ShiftStateRows
