import MathProofs.CorrelationGapBlockGridSmall52
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small52
def roots : List Triple:=[(0,0,45),(17,17,17),(17,17,18),(52,52,52)]
theorem zeros_checked : zeroCheck 52 (1100275020:ℤ) (-49378081:ℤ) (553945:ℤ) (1480646:ℤ) (70422:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 52 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(553945:ℤ)-(1480646:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small52

namespace Small53
def roots : List Triple:=[(0,0,45),(17,17,18),(17,18,18),(53,53,53)]
theorem zeros_checked : zeroCheck 53 (31080928860:ℤ) (-1379211923:ℤ) (15300547:ℤ) (40830786:ℤ) (1913022:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 53 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(15300547:ℤ)-(40830786:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small53

namespace Small54
def roots : List Triple:=[(0,0,46),(17,18,18),(18,18,18),(54,54,54)]
theorem zeros_checked : zeroCheck 54 (11938104:ℤ) (-524484:ℤ) (5760:ℤ) (15350:ℤ) (709:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 54 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(5760:ℤ)-(15350:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small54

namespace Small55
def roots : List Triple:=[(0,0,47),(18,18,18),(18,18,19),(55,55,55)]
theorem zeros_checked : zeroCheck 55 (1126910070:ℤ) (-47813283:ℤ) (507159:ℤ) (1355486:ℤ) (60954:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 55 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(507159:ℤ)-(1355486:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small55

namespace Small56
def roots : List Triple:=[(0,0,48),(18,18,19),(18,19,19),(56,56,56)]
theorem zeros_checked : zeroCheck 56 (23296439040:ℤ) (-977989328:ℤ) (10263476:ℤ) (27394134:ℤ) (1214451:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 56 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(10263476:ℤ)-(27394134:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small56
end
end MathProofs.CorrelationGapBlockGridReduction
