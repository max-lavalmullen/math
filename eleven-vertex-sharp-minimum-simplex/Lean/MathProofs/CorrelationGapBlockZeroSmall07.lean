import MathProofs.CorrelationGapBlockGridSmall07
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small7
def roots : List Triple:=[(0,0,6),(2,2,2),(2,2,3),(7,7,7)]
theorem zeros_checked : zeroCheck 7 (1554:ℤ) (-529:ℤ) (45:ℤ) (118:ℤ) (42:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 7 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(45:ℤ)-(118:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small7

namespace Small8
def roots : List Triple:=[(0,0,7),(2,2,3),(2,3,3),(8,8,8)]
theorem zeros_checked : zeroCheck 8 (56728:ℤ) (-17337:ℤ) (1319:ℤ) (3454:ℤ) (1088:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 8 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(1319:ℤ)-(3454:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small8

namespace Small9
def roots : List Triple:=[(0,0,7),(2,3,3),(3,3,3),(9,9,9)]
theorem zeros_checked : zeroCheck 9 (567:ℤ) (-165:ℤ) (12:ℤ) (31:ℤ) (9:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 9 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(12:ℤ)-(31:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small9

namespace Small10
def roots : List Triple:=[(0,0,9),(3,3,3),(3,3,4),(10,10,10)]
theorem zeros_checked : zeroCheck 10 (6570:ℤ) (-1549:ℤ) (91:ℤ) (242:ℤ) (60:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 10 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(91:ℤ)-(242:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small10

namespace Small11
def roots : List Triple:=[(0,0,9),(3,3,4),(3,4,4),(11,11,11)]
theorem zeros_checked : zeroCheck 11 (929709:ℤ) (-204272:ℤ) (11219:ℤ) (29529:ℤ) (6747:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 11 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(11219:ℤ)-(29529:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small11
end
end MathProofs.CorrelationGapBlockGridReduction
