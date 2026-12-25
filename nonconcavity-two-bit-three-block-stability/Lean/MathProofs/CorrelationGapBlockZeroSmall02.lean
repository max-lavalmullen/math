import MathProofs.CorrelationGapBlockGridSmall02
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small2
def roots : List Triple:=[(0,0,1),(0,0,2),(1,1,1),(2,2,2)]
theorem zeros_checked : zeroCheck 2 (6:ℤ) (-9:ℤ) (3:ℤ) (7:ℤ) (9:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 2 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(3:ℤ)-(7:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small2

namespace Small3
def roots : List Triple:=[(0,0,2),(0,0,3),(1,1,1),(3,3,3)]
theorem zeros_checked : zeroCheck 3 (54:ℤ) (-45:ℤ) (9:ℤ) (25:ℤ) (21:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 3 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(9:ℤ)-(25:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small3

namespace Small4
def roots : List Triple:=[(0,0,3),(1,1,1),(1,1,2),(4,4,4)]
theorem zeros_checked : zeroCheck 4 (156:ℤ) (-97:ℤ) (15:ℤ) (38:ℤ) (24:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 4 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(15:ℤ)-(38:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small4

namespace Small5
def roots : List Triple:=[(0,0,4),(1,1,2),(2,2,2),(5,5,5)]
theorem zeros_checked : zeroCheck 5 (680:ℤ) (-342:ℤ) (43:ℤ) (108:ℤ) (55:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 5 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(43:ℤ)-(108:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small5

namespace Small6
def roots : List Triple:=[(0,0,4),(0,0,5),(2,2,2),(6,6,6)]
theorem zeros_checked : zeroCheck 6 (2160:ℤ) (-972:ℤ) (108:ℤ) (280:ℤ) (123:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 6 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(108:ℤ)-(280:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small6
end
end MathProofs.CorrelationGapBlockGridReduction
