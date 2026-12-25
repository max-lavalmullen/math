import MathProofs.CorrelationGapBlockStabilityFinite125
import MathProofs.CorrelationGapBlockRayEndpoint
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 1500000
def endpointIndex:Fin 4:=⟨3,by decide⟩
def endpointNumerators:Fin 4→ℤ:=![-20916, 7734, -237144114, 476611398]
theorem endpoint_num_eq (i:Fin 4):gridNumerator c vstar i=endpointNumerators i:=by
  rw [gridNumerator,←matrix_eq,←win_feature,←eval_pCramer,evaluate_zero]
  fin_cases i <;> exact_mod_cast (show eval0 (pCramer AP winFeature _) = endpointNumerators _ from by decide)
theorem endpoint_coordinate_eq (i:Fin 4):gridCoordinate c vstar i=(endpointNumerators i:ℝ)/239454102:=by
  have H:=gridNumerator_eq c det_pos.ne' vstar i
  rw [endpoint_num_eq,det_eq] at H
  linarith
theorem endpoint_bottleneck :
    0<gridCoordinate c vstar endpointIndex ∧
    ∀i,w endpointIndex*gridCoordinate c vstar i≤w i*gridCoordinate c vstar endpointIndex:=by
  constructor
  · rw [endpoint_coordinate_eq]
    norm_num [endpointNumerators,endpointIndex,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · intro i
    fin_cases i <;> simp only [endpoint_coordinate_eq] <;> norm_num [endpointNumerators,endpointIndex,w,weights,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
def endpoint:ℝ:=286531250/714917097
theorem endpoint_value:w endpointIndex/gridCoordinate c vstar endpointIndex=endpoint:=by
  rw [endpoint_coordinate_eq]
  norm_num [endpointNumerators,endpointIndex,w,weights,endpoint,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem endpoint_interval (t:ℝ):
    (0≤t∧∀i,0≤w i-t*gridCoordinate c vstar i)↔0≤t∧t≤endpoint:=by
  rw [←endpoint_value]
  exact ray_parameter_interval _ _ endpointIndex
    (by intro i;fin_cases i <;> norm_num [w,weights])
    endpoint_bottleneck.1 endpoint_bottleneck.2 t
theorem endpoint_attained :
    ∃q:Law (Ground 3 125),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass c w (gridCoordinate c) vstar endpoint:=by
  rw [←endpoint_value]
  exact ray_endpoint_realized (by decide) c c_inj det_pos.ne' w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) vstar win_out endpointIndex
    (by intro i;fin_cases i <;> norm_num [w,weights]) endpoint_bottleneck.1 endpoint_bottleneck.2
#print axioms endpoint_interval
#print axioms endpoint_attained
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite125
