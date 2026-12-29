import MathProofs.CorrelationGapBlockGridSmall42
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small42
def roots : List Triple:=[(0,0,35),(13,14,14),(14,14,14),(42,42,42)]
theorem zeros_checked : zeroCheck 42 (4136580:ℤ) (-234808:ℤ) (3332:ℤ) (8869:ℤ) (528:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 42 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(3332:ℤ)-(8869:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small42

namespace Small43
def roots : List Triple:=[(0,0,37),(14,14,14),(14,14,15),(43,43,43)]
theorem zeros_checked : zeroCheck 43 (522013464:ℤ) (-28334306:ℤ) (384482:ℤ) (1027405:ℤ) (59097:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 43 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(384482:ℤ)-(1027405:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small43

namespace Small44
def roots : List Triple:=[(0,0,37),(14,14,15),(14,15,15),(44,44,44)]
theorem zeros_checked : zeroCheck 44 (16542847112:ℤ) (-885635154:ℤ) (11852194:ℤ) (31617902:ℤ) (1785703:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 44 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(11852194:ℤ)-(31617902:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small44

namespace Small45
def roots : List Triple:=[(0,0,38),(14,15,15),(15,15,15),(45,45,45)]
theorem zeros_checked : zeroCheck 45 (5617350:ℤ) (-297165:ℤ) (3930:ℤ) (10464:ℤ) (581:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 45 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(3930:ℤ)-(10464:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small45

namespace Small46
def roots : List Triple:=[(0,0,39),(15,15,15),(15,15,16),(46,46,46)]
theorem zeros_checked : zeroCheck 46 (506580750:ℤ) (-25701885:ℤ) (325965:ℤ) (871214:ℤ) (46842:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 46 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(325965:ℤ)-(871214:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small46
end
end MathProofs.CorrelationGapBlockGridReduction
