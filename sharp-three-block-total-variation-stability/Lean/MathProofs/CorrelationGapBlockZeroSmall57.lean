import MathProofs.CorrelationGapBlockGridSmall57
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small57
def roots : List Triple:=[(0,0,48),(18,19,19),(19,19,19),(57,57,57)]
theorem zeros_checked : zeroCheck 57 (91855728:ℤ) (-3819741:ℤ) (39710:ℤ) (105830:ℤ) (4629:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 57 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(39710:ℤ)-(105830:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small57

namespace Small58
def roots : List Triple:=[(0,0,50),(19,19,19),(19,19,20),(58,58,58)]
theorem zeros_checked : zeroCheck 58 (525543800:ℤ) (-21144226:ℤ) (212667:ℤ) (568434:ℤ) (24239:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 58 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(212667:ℤ)-(568434:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small58

namespace Small59
def roots : List Triple:=[(0,0,50),(19,19,20),(19,20,20),(59,59,59)]
theorem zeros_checked : zeroCheck 59 (262625375450:ℤ) (-10460561059:ℤ) (104161071:ℤ) (278029310:ℤ) (11697010:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 59 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(104161071:ℤ)-(278029310:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small59

namespace Small60
def roots : List Triple:=[(0,0,51),(19,20,20),(20,20,20),(60,60,60)]
theorem zeros_checked : zeroCheck 60 (60588000:ℤ) (-2391600:ℤ) (23600:ℤ) (62910:ℤ) (2613:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 60 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(23600:ℤ)-(62910:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small60

namespace Small61
def roots : List Triple:=[(0,0,52),(20,20,20),(20,20,21),(61,61,61)]
theorem zeros_checked : zeroCheck 61 (1043429400:ℤ) (-39914870:ℤ) (381710:ℤ) (1020289:ℤ) (41367:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 61 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(381710:ℤ)-(1020289:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small61
end
end MathProofs.CorrelationGapBlockGridReduction
