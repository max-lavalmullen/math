import MathProofs.CorrelationGapBlockGridSmall17
import MathProofs.CorrelationGapBlockZeroFinite
namespace MathProofs.CorrelationGapBlockGridReduction
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Small17
def roots : List Triple:=[(0,0,14),(5,5,6),(5,6,6),(17,17,17)]
theorem zeros_checked : zeroCheck 17 (13384882:ℤ) (-1880945:ℤ) (66063:ℤ) (175252:ℤ) (25784:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 17 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(66063:ℤ)-(175252:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small17

namespace Small18
def roots : List Triple:=[(0,0,15),(5,6,6),(6,6,6),(18,18,18)]
theorem zeros_checked : zeroCheck 18 (43740:ℤ) (-5976:ℤ) (204:ℤ) (539:ℤ) (76:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 18 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(204:ℤ)-(539:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small18

namespace Small19
def roots : List Triple:=[(0,0,16),(6,6,6),(6,6,7),(19,19,19)]
theorem zeros_checked : zeroCheck 19 (1242144:ℤ) (-152930:ℤ) (4706:ℤ) (12551:ℤ) (1635:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 19 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(4706:ℤ)-(12551:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small19

namespace Small20
def roots : List Triple:=[(0,0,17),(6,6,7),(6,7,7),(20,20,20)]
theorem zeros_checked : zeroCheck 20 (66973880:ℤ) (-7973298:ℤ) (237274:ℤ) (630386:ℤ) (78721:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 20 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(237274:ℤ)-(630386:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small20

namespace Small21
def roots : List Triple:=[(0,0,17),(6,7,7),(7,7,7),(21,21,21)]
theorem zeros_checked : zeroCheck 21 (1626849:ℤ) (-188993:ℤ) (5488:ℤ) (14525:ℤ) (1749:ℤ) roots:=by decide
theorem zero_classified (i j k:ℕ)(ij:i≤j)(jk:j≤k)
    (Z:ZeroAt 21 coeff.a coeff.b coeff.c coeff.d coeff.e i j k): (i,j,k)∈roots:=by
  exact finite_zero_list (by norm_num : 2*(5488:ℤ)-(14525:ℤ)<0) check zeros_checked i j k ij jk Z
#print axioms zero_classified
end Small21
end
end MathProofs.CorrelationGapBlockGridReduction
