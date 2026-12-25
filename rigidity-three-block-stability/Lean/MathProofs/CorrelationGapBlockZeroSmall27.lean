import MathProofs.CorrelationGapBlockGridSmall27
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small27
def roots : List Triple:=[(0,0,22),(8,9,9),(9,9,9),(27,27,27)]
theorem zeros_checked : zeroCheck 27 (657558:ℤ) (-58797:ℤ) (1314:ℤ) (3488:ℤ) (325:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 27 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(1314:ℤ)-(3488:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small27

namespace Small28
def roots : List Triple:=[(0,0,24),(9,9,9),(9,9,10),(28,28,28)]
theorem zeros_checked : zeroCheck 28 (6586272:ℤ) (-549396:ℤ) (11457:ℤ) (30592:ℤ) (2703:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 28 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(11457:ℤ)-(30592:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small28

namespace Small29
def roots : List Triple:=[(0,0,25),(9,9,10),(9,10,10),(29,29,29)]
theorem zeros_checked : zeroCheck 29 (155746675:ℤ) (-12710567:ℤ) (259228:ℤ) (690715:ℤ) (59315:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 29 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(259228:ℤ)-(690715:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small29

namespace Small30
def roots : List Triple:=[(0,0,25),(9,10,10),(10,10,10),(30,30,30)]
theorem zeros_checked : zeroCheck 30 (1057500:ℤ) (-84800:ℤ) (1700:ℤ) (4515:ℤ) (378:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 30 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(1700:ℤ)-(4515:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small30

namespace Small31
def roots : List Triple:=[(0,0,27),(10,10,10),(10,10,11),(31,31,31)]
theorem zeros_checked : zeroCheck 31 (962550:ℤ) (-72505:ℤ) (1365:ℤ) (3647:ℤ) (291:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 31 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(1365:ℤ)-(3647:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small31
end
end MathProofs.CorrelationGapBlockGridReduction
