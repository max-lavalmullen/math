import MathProofs.CorrelationGapBlockEndpointLarge20
import MathProofs.CorrelationGapBlockEndpointRate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability20
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def endpointNum:ZP:=mul LP (mul (endpointWeights endpointIndex) (pDet4 AP))
def endpointMass:ZP:=[1336727364, 768883803, 165845889, 15898680, 571536]
def endpointDen:ZP:=mul endpointMass (endpointCramers endpointIndex)
theorem endpoint_mass_eval (n:ℕ):evaluate endpointMass n=Wmass n:=by
  simp [endpointMass,evaluate,Wmass,Case20.mass] <;> push_cast <;> ring
theorem endpoint_den_pos:positive endpointDen=true:=by decide
theorem endpoint_rate_plus:nonneg (add (endpointRateAllowance endpointDen 54)
    (endpointRateError endpointNum endpointDen 49 54))=true:=by decide
theorem endpoint_rate_minus:nonneg (sub (endpointRateAllowance endpointDen 54)
    (endpointRateError endpointNum endpointDen 49 54))=true:=by decide
theorem endpoint_formula (n:ℕ):
    evaluate endpointNum n/evaluate endpointDen n=(L n:ℝ)*endpoint n:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have G:0<gridCoordinate (c n) (vstar n) endpointIndex:=(endpoint_bottleneck n).1
  unfold endpointNum endpointDen
  rw [eval_mul endpointMass (endpointCramers endpointIndex),endpoint_mass_eval,endpoint_cramer_eval,gridNumerator_eq _ D.ne']
  rw [eval_mul,eval_L,eval_mul,endpoint_weight_eval,eval_pDet4,matrix_eq]
  unfold endpoint w
  field_simp [D.ne',G.ne',(Wmass_pos n).ne'] <;> ring
theorem endpoint_rate (n:ℕ):|(n:ℝ)*((L n:ℝ)*endpoint n-(49:ℝ)/54)|≤1/7:=by
  have H:=endpoint_rate_from_coeff endpointNum endpointDen 49 54
    (by decide) endpoint_den_pos endpoint_rate_plus endpoint_rate_minus n (by positivity)
  rw [endpoint_formula] at H
  exact H
theorem endpoint_limit : Tendsto (fun n:ℕ=>(L n:ℝ)*endpoint n) atTop (𝓝 ((49:ℝ)/54)):=
  endpoint_rate_implies_limit _ _ endpoint_rate
#print axioms endpoint_rate
#print axioms endpoint_limit
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability20
