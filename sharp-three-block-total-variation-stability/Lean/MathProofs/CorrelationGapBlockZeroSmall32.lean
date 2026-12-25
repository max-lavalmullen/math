import MathProofs.CorrelationGapBlockGridSmall32
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small32
def roots : List Triple:=[(0,0,27),(10,10,11),(10,11,11),(32,32,32)]
theorem zeros_checked : zeroCheck 32 (892754784:ℤ) (-65943081:ℤ) (1217707:ℤ) (3244404:ℤ) (252375:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 32 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(1217707:ℤ)-(3244404:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small32

namespace Small33
def roots : List Triple:=[(0,0,28),(10,11,11),(11,11,11),(33,33,33)]
theorem zeros_checked : zeroCheck 33 (17776836:ℤ) (-1292159:ℤ) (23474:ℤ) (62414:ℤ) (4743:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 33 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(23474:ℤ)-(62414:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small33

namespace Small34
def roots : List Triple:=[(0,0,29),(11,11,11),(11,11,12),(34,34,34)]
theorem zeros_checked : zeroCheck 34 (250900518:ℤ) (-17228695:ℤ) (295757:ℤ) (790062:ℤ) (57480:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 34 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(295757:ℤ)-(790062:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small34

namespace Small35
def roots : List Triple:=[(0,0,30),(11,11,12),(11,12,12),(35,35,35)]
theorem zeros_checked : zeroCheck 35 (276368190:ℤ) (-18644123:ℤ) (314395:ℤ) (838122:ℤ) (59574:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 35 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(314395:ℤ)-(838122:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small35

namespace Small36
def roots : List Triple:=[(0,0,30),(11,12,12),(12,12,12),(36,36,36)]
theorem zeros_checked : zeroCheck 36 (738720:ℤ) (-49104:ℤ) (816:ℤ) (2170:ℤ) (151:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 36 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(816:ℤ)-(2170:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small36
end
end MathProofs.CorrelationGapBlockGridReduction
