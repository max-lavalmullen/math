import MathProofs.CorrelationGapBlockGridSmall12
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small12
def roots : List Triple:=[(0,0,9),(0,0,10),(3,4,4),(4,4,4),(12,12,12)]
theorem zeros_checked : zeroCheck 12 (1440:ℤ) (-304:ℤ) (16:ℤ) (42:ℤ) (9:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 12 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(16:ℤ)-(42:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small12

namespace Small13
def roots : List Triple:=[(0,0,11),(4,4,4),(4,4,5),(13,13,13)]
theorem zeros_checked : zeroCheck 13 (128128:ℤ) (-23132:ℤ) (1044:ℤ) (2775:ℤ) (529:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 13 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(1044:ℤ)-(2775:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small13

namespace Small14
def roots : List Triple:=[(0,0,12),(4,4,5),(4,5,5),(14,14,14)]
theorem zeros_checked : zeroCheck 14 (5563152:ℤ) (-953724:ℤ) (40844:ℤ) (108132:ℤ) (19353:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 14 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(40844:ℤ)-(108132:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small14

namespace Small15
def roots : List Triple:=[(0,0,12),(4,5,5),(5,5,5),(15,15,15)]
theorem zeros_checked : zeroCheck 15 (94500:ℤ) (-15675:ℤ) (650:ℤ) (1710:ℤ) (291:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 15 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(650:ℤ)-(1710:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small15

namespace Small16
def roots : List Triple:=[(0,0,14),(5,5,5),(5,5,6),(16,16,16)]
theorem zeros_checked : zeroCheck 16 (1428000:ℤ) (-209030:ℤ) (7645:ℤ) (20376:ℤ) (3153:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 16 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(7645:ℤ)-(20376:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small16
end
end MathProofs.CorrelationGapBlockGridReduction
