import MathProofs.CorrelationGapBlockGridSmall67
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small67
def roots : List Triple:=[(0,0,57),(22,22,22),(22,22,23),(67,67,67)]
theorem zeros_checked : zeroCheck 67 (2432489136:ℤ) (-84715598:ℤ) (737550:ℤ) (1971589:ℤ) (72777:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 67 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(737550:ℤ)-(1971589:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small67

namespace Small68
def roots : List Triple:=[(0,0,58),(22,22,23),(22,23,23),(68,68,68)]
theorem zeros_checked : zeroCheck 68 (359721228352:ℤ) (-12420097304:ℤ) (107207020:ℤ) (286223698:ℤ) (10443251:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 68 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(107207020:ℤ)-(286223698:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small68

namespace Small69
def roots : List Triple:=[(0,0,58),(22,23,23),(23,23,23),(69,69,69)]
theorem zeros_checked : zeroCheck 69 (717682662:ℤ) (-24585275:ℤ) (210542:ℤ) (561476:ℤ) (20259:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 69 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(210542:ℤ)-(561476:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small69

namespace Small70
def roots : List Triple:=[(0,0,60),(23,23,23),(23,23,24),(70,70,70)]
theorem zeros_checked : zeroCheck 70 (128420040:ℤ) (-4280714:ℤ) (35673:ℤ) (95354:ℤ) (3369:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 70 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(35673:ℤ)-(95354:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small70

namespace Small71
def roots : List Triple:=[(0,0,61),(23,23,24),(23,24,24),(71,71,71)]
theorem zeros_checked : zeroCheck 71 (493907772713:ℤ) (-16328394852:ℤ) (134943379:ℤ) (360331697:ℤ) (12589735:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 71 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(134943379:ℤ)-(360331697:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small71
end
end MathProofs.CorrelationGapBlockGridReduction
