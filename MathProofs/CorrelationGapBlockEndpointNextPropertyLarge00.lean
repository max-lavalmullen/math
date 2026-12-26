import MathProofs.CorrelationGapBlockEndpointNextRate00
import MathProofs.CorrelationGapBlockEndpointTVLarge00
import MathProofs.CorrelationGapBlockEndpointNextProperty
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability00
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def nextSlope (n:ℕ):ℝ:=nextGamma n*(z n).e*(L n:ℝ)^3
theorem sharpK_pos_next (n:ℕ):0<sharpK n:=by
  unfold sharpK
  have P:=evaluate_positive Pstar n (by positivity) winner_cost_positive
  have B:=evaluate_positive Bpoly n (by positivity) winner_num_positive
  have Lp:0<(L n:ℝ):=by exact_mod_cast (show 0<L n from by unfold L;omega)
  positivity
theorem tv_cap_next (n:ℕ):tvCap n=endpoint n*evaluate Bpoly n/(2*(gridMatrix (c n)).det):=by
  unfold tvCap endpoint
  rw [bpoly_eval,gridNumerator_eq (c n) (next_det_pos n).ne']
  have D:=next_det_pos n
  have A:0<gridCoordinate (c n) (vstar n) endpointIndex:=(endpoint_bottleneck n).1
  field_simp [D.ne',A.ne'] <;> ring <;> simp
theorem next_actual_segment (n:ℕ):SharpNextSegment (L n) (sharpK n) (tvCap n) (nextSlope n):=by
  obtain ⟨η,hη,Hη⟩:=next_exact_segment n
  have Kp:=sharpK_pos_next n
  have Dp:=next_det_pos n
  have Tp:=next_endpoint_pos n
  have Bp:=evaluate_positive Bpoly n (by positivity) winner_num_positive
  have Pp:=evaluate_positive Pstar n (by positivity) winner_cost_positive
  have Lp:0<(L n:ℝ):=by exact_mod_cast (show 0<L n from by unfold L;omega)
  have ep:=z_epos n
  have ratio:=next_ratio_strict n
  change 0<nextSlope n/sharpK n∧nextSlope n/sharpK n<1 at ratio
  have G0:endpoint n*gridResidual (z n) (vstar n)=(z n).e*(L n:ℝ)^3*(tvCap n/sharpK n):=by
    rw [tv_cap_next,←pstar_eval,c_det]
    unfold sharpK
    field_simp [ep.ne',Lp.ne',Bp.ne',Pp.ne'] <;> ring
  have A:nextGamma n*(endpoint n*gridResidual (z n) (vstar n))+nextBeta n*w n nextIndex=tvCap n:=by
    rw [tv_cap_next,mul_div_assoc,←(next_affine_values n).1,next_endpoint_eq]
    ring
  apply next_segment_from_fixed (sharpK n) (tvCap n) (nextSlope n) ((z n).e*(L n:ℝ)^3)
    (nextGamma n) (nextBeta n*w n nextIndex) (endpoint n*gridResidual (z n) (vstar n))
    η (basisMass (c n) (w n))
  · exact sharp_distance_from_fixed _ _ _ (sharp_stability n).1
      (sharp_nearest_from_fixed _ _ (sharp_stability n) (optimal_basis n)) (sharp_tv_range n)
  · exact Kp
  · rw [tv_cap_next];positivity
  · exact (div_pos_iff_of_pos_right Kp).mp ratio.1
  · simpa using (div_lt_iff₀ Kp).mp ratio.2
  · positivity
  · exact hη
  · exact G0
  · unfold nextSlope;ring
  · exact A
  · exact (sharp_stability n).1
  · exact optimal_basis n
  · exact Hη
#print axioms next_actual_segment
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability00
