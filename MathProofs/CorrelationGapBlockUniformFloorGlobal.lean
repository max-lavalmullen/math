import MathProofs.CorrelationGapBlockAllCellFloorActual
import MathProofs.CorrelationGapBlockEndpointFloorActual
namespace MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Global
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def knot:Fin 10 → ℚ:=![(0:ℚ),(1/9:ℚ),(1/8:ℚ),(1/6:ℚ),(4/15:ℚ),(7/15:ℚ),(202/177:ℚ),(38/27:ℚ),(37/26:ℚ),(32/21:ℚ)]
def best:Fin 10 → Fin 11:=![0,1,2,4,5,6,7,8,9,10]
def branch:Fin 11 → Fin 10:=![0,1,2,2,3,4,5,6,7,8,9]
def left:Fin 10 → Fin 16:=![0,2,3,4,5,7,10,13,14,15]
def right:Fin 10 → Fin 16:=![0,3,4,5,6,8,11,14,15,15]
def value:Fin 10 → ℚ:=![(1/12:ℚ),(1/9:ℚ),(1/24:ℚ),(1/4:ℚ),(1/635:ℚ),(1/10:ℚ),(1/59:ℚ),(1/27:ℚ),(55/13052:ℚ),(1/21:ℚ)]
def endRadius(k:Fin 11):ℚ:=(Endpoints.cert k).m*(Endpoints.cert k).lo+(Endpoints.cert k).b
def openRadius(k:Fin 16)(g:ℚ):ℚ:=(AllCells.cert k).m*g+(AllCells.cert k).b
theorem best_branch(e:Fin 10):branch (best e)=e:=by revert e;decide +kernel
theorem branch_gap(k:Fin 11):(Endpoints.cert k).lo=knot (branch k):=by revert k;decide +kernel
theorem best_value(e:Fin 10):endRadius (best e)=value e:=by revert e;decide +kernel
theorem branch_upper(k:Fin 11):endRadius k ≤ value (branch k):=by revert k;decide +kernel
theorem branch_unique(k:Fin 11):endRadius k=value (branch k) ↔ k=best (branch k):=by revert k;decide +kernel
theorem endpoint_bound(e:Fin 10):value e ≤ 1/4:=by revert e;decide +kernel
theorem endpoint_max(e:Fin 10):value e=1/4 ↔ e=3:=by revert e;decide +kernel
theorem left_at_knot(e:Fin 10)(he:e ≠ 0):(AllCells.cert (left e)).hi=knot e:=by revert e;decide +kernel
theorem right_at_knot(e:Fin 10)(he:e ≠ 9):(AllCells.cert (right e)).lo=knot e:=by revert e;decide +kernel
theorem every_jump(e:Fin 10):
    (e ≠ 0 ∧ openRadius (left e) (knot e) ≠ value e) ∨
    (e ≠ 9 ∧ openRadius (right e) (knot e) ≠ value e):=by revert e;decide +kernel

theorem interior_strict(k:Fin 16)(g:ℝ)(cl:((AllCells.cert k).lo:ℝ) ≤ g)(ch:g ≤ ((AllCells.cert k).hi:ℝ)):
    radius (AllCells.cert k) g<1/4:=by
  have E:radius (AllCells.cert k) g ≤ 1/7:=(AllCells.radius_global k g cl ch).1
  linarith
theorem end_max_actual(k:Fin 11):radius (Endpoints.cert k) ((Endpoints.cert k).lo:ℝ) ≤ 1/4 ∧
    (radius (Endpoints.cert k) ((Endpoints.cert k).lo:ℝ)=1/4 ↔ (Endpoints.cert k).lo=1/6):=by
  refine ⟨Endpoints.radius_max k,?_⟩
  rw [Endpoints.radius_eq_max]
  revert k;decide +kernel
#print axioms best_value
#print axioms branch_upper
#print axioms branch_unique
#print axioms endpoint_max
#print axioms left_at_knot
#print axioms right_at_knot
#print axioms every_jump
#print axioms interior_strict
#print axioms end_max_actual
end
end MathProofs.CorrelationGapBlockGridReduction.ThreeMinimumTV.Global.DiameterGrid.UniformFloorCertificate.Global
