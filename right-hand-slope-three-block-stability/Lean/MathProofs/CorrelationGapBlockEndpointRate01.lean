import MathProofs.CorrelationGapBlockEndpointLarge01
import MathProofs.CorrelationGapBlockEndpointRate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability01
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def endpointNum:ZP:=mul (endpointWeights endpointIndex) (pDet4 AP)
def endpointMass:ZP:=[155256372, 152979993, 56524059, 9281790, 571536]
def endpointDen:ZP:=mul endpointMass (endpointCramers endpointIndex)
theorem endpoint_mass_eval (n:ℕ):evaluate endpointMass n=Wmass n:=by
  simp [endpointMass,evaluate,Wmass,Case01.mass] <;> push_cast <;> ring
theorem endpoint_den_pos:positive endpointDen=true:=by decide
theorem endpoint_rate_plus:nonneg (add (endpointRateAllowance endpointDen 72)
    (endpointRateError endpointNum endpointDen 29 72))=true:=by decide
theorem endpoint_rate_minus:nonneg (sub (endpointRateAllowance endpointDen 72)
    (endpointRateError endpointNum endpointDen 29 72))=true:=by decide
theorem endpoint_formula (n:ℕ):
    evaluate endpointNum n/evaluate endpointDen n=endpoint n:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have G:0<gridCoordinate (c n) (vstar n) endpointIndex:=(endpoint_bottleneck n).1
  unfold endpointNum endpointDen
  rw [eval_mul endpointMass (endpointCramers endpointIndex),endpoint_mass_eval,endpoint_cramer_eval,gridNumerator_eq _ D.ne']
  rw [eval_mul,endpoint_weight_eval,eval_pDet4,matrix_eq]
  unfold endpoint w
  field_simp [D.ne',G.ne',(Wmass_pos n).ne'] <;> ring
theorem endpoint_rate (n:ℕ):|(n:ℝ)*(endpoint n-(29:ℝ)/72)|≤1/7:=by
  have H:=endpoint_rate_from_coeff endpointNum endpointDen 29 72
    (by decide) endpoint_den_pos endpoint_rate_plus endpoint_rate_minus n (by positivity)
  rw [endpoint_formula] at H
  exact H
theorem endpoint_limit : Tendsto (endpoint) atTop (𝓝 ((29:ℝ)/72)):=
  endpoint_rate_implies_limit _ _ endpoint_rate
#print axioms endpoint_rate
#print axioms endpoint_limit
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability01
