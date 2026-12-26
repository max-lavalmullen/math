import MathProofs.CorrelationGapBlockEndpointRate06
import MathProofs.CorrelationGapBlockEndpointTV
import MathProofs.CorrelationGapBlockEndpointTVRate
import MathProofs.CorrelationGapBlockRayGroupLarge00
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability06
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def tvCap (n:ℕ):ℝ:=w n endpointIndex*gridNormNumerator (c n) (vstar n)/
    (2*gridNumerator (c n) (vstar n) endpointIndex)
theorem sharp_tv_range (n:ℕ)(d:ℝ):
    (∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      tvDistance (gridProb q) (basisMass (c n) (w n))=sharpK n*(threeOpt (L n)-expect q coverage)∧
      tvDistance (gridProb q) (basisMass (c n) (w n))=d) ↔ 0≤d∧d≤tvCap n:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have H:=classified_sharp_tv_range (by unfold L;omega) (c n) (c_inj n) D.ne' (w n) (w_moment n)
    (vstar n) (win_out n) endpointIndex (fun i=>(weights_pos n i).le)
    (endpoint_bottleneck n).1 (endpoint_bottleneck n).2
    (fun q=>tvDistance (gridProb q) (basisMass (c n) (w n))=
      sharpK n*(threeOpt (L n)-expect q coverage)) (sharp_ray n) d
  rw [ray_tv_endpoint_formula _ _ _ _ D (endpoint_bottleneck n).1] at H
  exact H

def tvNum:ZP:=mul LP (mul (endpointWeights endpointIndex) Bpoly)
def tvDen:ZP:=scale 2 endpointDen
theorem tv_den_pos:positive tvDen=true:=by decide
theorem tv_rate_plus:nonneg (add (tvRateAllowance tvDen 108)
    (tvRateError tvNum tvDen 245 108))=true:=by decide
theorem tv_rate_minus:nonneg (sub (tvRateAllowance tvDen 108)
    (tvRateError tvNum tvDen 245 108))=true:=by decide
theorem tv_cap_formula (n:ℕ):
    evaluate tvNum n/evaluate tvDen n=(L n:ℝ)*tvCap n:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  have G:0<gridCoordinate (c n) (vstar n) endpointIndex:=(endpoint_bottleneck n).1
  unfold tvNum tvDen endpointDen
  rw [eval_scale,eval_mul endpointMass (endpointCramers endpointIndex),endpoint_mass_eval,endpoint_cramer_eval]
  rw [eval_mul,eval_L,eval_mul,endpoint_weight_eval,bpoly_eval]
  unfold tvCap w
  rw [gridNumerator_eq _ D.ne']
  field_simp [D.ne',G.ne',(Wmass_pos n).ne'] <;> ring <;> simp
theorem tv_cap_rate (n:ℕ):|(n:ℝ)*((L n:ℝ)*tvCap n-(245:ℝ)/108)|≤1/3:=by
  have H:=tv_rate_from_coeff tvNum tvDen 245 108
    (by decide) tv_den_pos tv_rate_plus tv_rate_minus n (by positivity)
  rw [tv_cap_formula] at H
  exact H
theorem tv_cap_limit : Tendsto (fun n:ℕ=>(L n:ℝ)*tvCap n) atTop (𝓝 ((245:ℝ)/108)):=tv_rate_implies_limit _ _ tv_cap_rate
#print axioms sharp_tv_range
#print axioms tv_cap_rate
#print axioms tv_cap_limit
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability06
