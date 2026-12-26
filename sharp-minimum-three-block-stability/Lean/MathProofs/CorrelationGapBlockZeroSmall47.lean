import MathProofs.CorrelationGapBlockGridSmall47
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small47
def roots : List Triple:=[(0,0,40),(15,15,16),(15,16,16),(47,47,47)]
theorem zeros_checked : zeroCheck 47 (17937281160:ℤ) (-898461589:ℤ) (11250739:ℤ) (30015000:ℤ) (1586568:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 47 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(11250739:ℤ)-(30015000:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small47

namespace Small48
def roots : List Triple:=[(0,0,40),(15,16,16),(16,16,16),(48,48,48)]
theorem zeros_checked : zeroCheck 48 (7096320:ℤ) (-351488:ℤ) (4352:ℤ) (11592:ℤ) (603:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 48 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(4352:ℤ)-(11592:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small48

namespace Small49
def roots : List Triple:=[(0,0,42),(16,16,16),(16,16,17),(49,49,49)]
theorem zeros_checked : zeroCheck 49 (54001920:ℤ) (-2571968:ℤ) (30624:ℤ) (81841:ℤ) (4131:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 49 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(30624:ℤ)-(81841:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small49

namespace Small50
def roots : List Triple:=[(0,0,43),(16,16,17),(16,17,17),(50,50,50)]
theorem zeros_checked : zeroCheck 50 (42392126200:ℤ) (-1994938208:ℤ) (23466856:ℤ) (62626408:ℤ) (3110807:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 50 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(23466856:ℤ)-(62626408:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small50

namespace Small51
def roots : List Triple:=[(0,0,43),(16,17,17),(17,17,17),(51,51,51)]
theorem zeros_checked : zeroCheck 51 (157810473:ℤ) (-7348403:ℤ) (85544:ℤ) (227885:ℤ) (11151:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 51 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(85544:ℤ)-(227885:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small51
end
end MathProofs.CorrelationGapBlockGridReduction
