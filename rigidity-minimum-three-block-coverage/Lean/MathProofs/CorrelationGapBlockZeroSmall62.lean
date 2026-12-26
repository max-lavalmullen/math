import MathProofs.CorrelationGapBlockGridSmall62
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small62
def roots : List Triple:=[(0,0,53),(20,20,21),(20,21,21),(62,62,62)]
theorem zeros_checked : zeroCheck 62 (15761765612:ℤ) (-597223086:ℤ) (5657194:ℤ) (15101672:ℤ) (604501:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 62 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(5657194:ℤ)-(15101672:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small62

namespace Small63
def roots : List Triple:=[(0,0,53),(20,21,21),(21,21,21),(63,63,63)]
theorem zeros_checked : zeroCheck 63 (151667397:ℤ) (-5697573:ℤ) (53508:ℤ) (142653:ℤ) (5641:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 63 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(53508:ℤ)-(142653:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small63

namespace Small64
def roots : List Triple:=[(0,0,55),(21,21,21),(21,21,22),(64,64,64)]
theorem zeros_checked : zeroCheck 64 (3770585280:ℤ) (-137474561:ℤ) (1253063:ℤ) (3349342:ℤ) (129432:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 64 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(1253063:ℤ)-(3349342:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small64

namespace Small65
def roots : List Triple:=[(0,0,55),(21,21,22),(21,22,22),(65,65,65)]
theorem zeros_checked : zeroCheck 65 (17203847375:ℤ) (-621587190:ℤ) (5614363:ℤ) (14989073:ℤ) (572209:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 65 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(5614363:ℤ)-(14989073:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small65

namespace Small66
def roots : List Triple:=[(0,0,56),(21,22,22),(22,22,22),(66,66,66)]
theorem zeros_checked : zeroCheck 66 (292479264:ℤ) (-10481020:ℤ) (93896:ℤ) (250360:ℤ) (9447:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 66 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(93896:ℤ)-(250360:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small66
end
end MathProofs.CorrelationGapBlockGridReduction
