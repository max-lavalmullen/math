import MathProofs.CorrelationGapBlockEndpointFinite125
import MathProofs.CorrelationGapBlockEndpointTV
import MathProofs.CorrelationGapBlockRayGroupFinite05
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000

def tvCap:ℝ:=22761045944312500/28531638577763649
theorem tv_cap_exact:
    (w endpointIndex/gridCoordinate c vstar endpointIndex)*
      ((1+∑i,|gridCoordinate c vstar i|)/2)=tvCap:=by
  rw [endpoint_value]
  simp_rw [endpoint_coordinate_eq]
  norm_num [endpoint,endpointNumerators,tvCap,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,abs_div]
theorem sharp_tv_range (d:ℝ):
    (∃q:Law (Ground 3 125),IsPI q (fun _=>1/3)∧
      tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 125-expect q coverage)∧
      tvDistance (gridProb q) (basisMass c w)=d) ↔ 0≤d∧d≤tvCap:=by
  have H:=classified_sharp_tv_range (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out endpointIndex
    (by intro i;fin_cases i <;> norm_num [w,weights]) endpoint_bottleneck.1 endpoint_bottleneck.2
    (fun q=>tvDistance (gridProb q) (basisMass c w)=sharpK*(threeOpt 125-expect q coverage)) sharp_ray d
  rw [tv_cap_exact] at H
  exact H
#print axioms sharp_tv_range
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
