import MathProofs.CorrelationGapBlockGridSmall37
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small37
def roots : List Triple:=[(0,0,32),(12,12,12),(12,12,13),(37,37,37)]
theorem zeros_checked : zeroCheck 37 (107028864:ℤ) (-6752652:ℤ) (106500:ℤ) (284561:ℤ) (19023:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 37 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(106500:ℤ)-(284561:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small37

namespace Small38
def roots : List Triple:=[(0,0,32),(12,12,13),(12,13,13),(38,38,38)]
theorem zeros_checked : zeroCheck 38 (5935473536:ℤ) (-368468124:ℤ) (5718268:ℤ) (15246548:ℤ) (997771:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 38 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(5718268:ℤ)-(15246548:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small38

namespace Small39
def roots : List Triple:=[(0,0,33),(12,13,13),(13,13,13),(39,39,39)]
theorem zeros_checked : zeroCheck 39 (13702689:ℤ) (-839085:ℤ) (12844:ℤ) (34177:ℤ) (2193:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 39 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(12844:ℤ)-(34177:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small39

namespace Small40
def roots : List Triple:=[(0,0,34),(13,13,13),(13,13,14),(40,40,40)]
theorem zeros_checked : zeroCheck 40 (110093360:ℤ) (-6424418:ℤ) (93717:ℤ) (250424:ℤ) (15485:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 40 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(93717:ℤ)-(250424:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small40

namespace Small41
def roots : List Triple:=[(0,0,35),(13,13,14),(13,14,14),(41,41,41)]
theorem zeros_checked : zeroCheck 41 (10391548195:ℤ) (-597429542:ℤ) (8586519:ℤ) (22899541:ℤ) (1388429:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 41 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(8586519:ℤ)-(22899541:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small41
end
end MathProofs.CorrelationGapBlockGridReduction
