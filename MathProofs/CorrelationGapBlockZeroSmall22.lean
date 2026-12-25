import MathProofs.CorrelationGapBlockGridSmall22
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small22
def roots : List Triple:=[(0,0,19),(7,7,7),(7,7,8),(22,22,22)]
theorem zeros_checked : zeroCheck 22 (6287974:ℤ) (-668101:ℤ) (17745:ℤ) (47350:ℤ) (5326:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 22 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(17745:ℤ)-(47350:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small22

namespace Small23
def roots : List Triple:=[(0,0,19),(7,7,8),(7,8,8),(23,23,23)]
theorem zeros_checked : zeroCheck 23 (84347555:ℤ) (-8709994:ℤ) (224771:ℤ) (598043:ℤ) (64861:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 23 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(224771:ℤ)-(598043:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small23

namespace Small24
def roots : List Triple:=[(0,0,20),(7,8,8),(8,8,8),(24,24,24)]
theorem zeros_checked : zeroCheck 24 (426240:ℤ) (-43072:ℤ) (1088:ℤ) (2884:ℤ) (303:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 24 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(1088:ℤ)-(2884:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small24

namespace Small25
def roots : List Triple:=[(0,0,21),(8,8,8),(8,8,9),(25,25,25)]
theorem zeros_checked : zeroCheck 25 (3208800:ℤ) (-299884:ℤ) (7004:ℤ) (18705:ℤ) (1851:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 25 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(7004:ℤ)-(18705:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small25

namespace Small26
def roots : List Triple:=[(0,0,22),(8,8,9),(8,9,9),(26,26,26)]
theorem zeros_checked : zeroCheck 26 (104612222:ℤ) (-9537483:ℤ) (217381:ℤ) (578558:ℤ) (55465:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 26 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(217381:ℤ)-(578558:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small26
end
end MathProofs.CorrelationGapBlockGridReduction
