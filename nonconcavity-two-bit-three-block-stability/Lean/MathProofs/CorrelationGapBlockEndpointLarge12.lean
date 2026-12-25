import MathProofs.CorrelationGapBlockStabilityLarge12
import MathProofs.CorrelationGapBlockRayEndpoint
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability12
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def endpointWeights:Fin 4→ZP:=![[1125000, 945000, 264600, 24696], [198750, 167550, 47082, 4410], [17437500, 19710000, 8353800, 1573488, 111132], [73747500, 82923600, 34964304, 6552000, 460404]]
def endpointCramers:Fin 4→ZP:=![[29868750, 33770250, 14316210, 2697030, 190512, 0], [34650, 29052, 8118, 756, 0, 0], [46676250, 52227450, 21914118, 4086558, 285768, 0], [-45743400, -51444702, -21695184, -4066146, -285768, 0]]
def endpointIndex:Fin 4:=0
theorem endpoint_weight_eval (n:ℕ)(i:Fin 4):
    evaluate (endpointWeights i) n=wRaw n i:=by
  fin_cases i <;> simp [endpointWeights,evaluate,wRaw,Case12.weights] <;> push_cast <;> ring
theorem endpoint_cramer_poly (i:Fin 4):pCramer AP winFeature i=endpointCramers i:=by
  fin_cases i <;> decide
theorem endpoint_cramer_eval (n:ℕ)(i:Fin 4):
    evaluate (endpointCramers i) n=gridNumerator (c n) (vstar n) i:=by
  rw [←endpoint_cramer_poly,eval_pCramer,matrix_eq,win_feature]
  rfl
theorem endpoint_cramer_pos:positive (endpointCramers endpointIndex)=true:=by decide
theorem endpoint_cross_nonneg (i:Fin 4):
    nonneg (sub (mul (endpointWeights i) (endpointCramers endpointIndex))
      (mul (endpointWeights endpointIndex) (endpointCramers i)))=true:=by
  fin_cases i <;> decide
theorem endpoint_bottleneck (n:ℕ):
    0<gridCoordinate (c n) (vstar n) endpointIndex ∧
    ∀i,w n endpointIndex*gridCoordinate (c n) (vstar n) i≤
      w n i*gridCoordinate (c n) (vstar n) endpointIndex:=by
  have D:0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
  apply ray_raw_bottleneck (w n) (gridCoordinate (c n) (vstar n)) (wRaw n)
    (gridNumerator (c n) (vstar n)) (Wmass n) (gridMatrix (c n)).det (Wmass_pos n) D endpointIndex
  · intro i
    unfold w
    field_simp [(Wmass_pos n).ne']
  · exact gridNumerator_eq (c n) D.ne' (vstar n)
  · rw [←endpoint_cramer_eval]
    exact evaluate_positive _ _ (by positivity) endpoint_cramer_pos
  · intro i
    have H:=evaluate_nonneg _ (n:ℝ) (by positivity) (endpoint_cross_nonneg i)
    simp only [eval_sub,eval_mul,endpoint_weight_eval,endpoint_cramer_eval] at H
    linarith
def endpoint (n:ℕ):ℝ:=w n endpointIndex/gridCoordinate (c n) (vstar n) endpointIndex
theorem endpoint_interval (n:ℕ)(t:ℝ):
    (0≤t∧∀i,0≤w n i-t*gridCoordinate (c n) (vstar n) i) ↔ 0≤t∧t≤endpoint n:=
  ray_parameter_interval _ _ endpointIndex (fun i=>(weights_pos n i).le)
    (endpoint_bottleneck n).1 (endpoint_bottleneck n).2 t
theorem endpoint_attained (n:ℕ):
    ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
      gridProb q=perturbMass (c n) (w n) (gridCoordinate (c n)) (vstar n) (endpoint n):=
  ray_endpoint_realized (by unfold L;omega) (c n) (c_inj n) (by rw [c_det];exact (z_epos n).ne')
    (w n) (w_moment n) (vstar n) (win_out n) endpointIndex
    (fun i=>(weights_pos n i).le) (endpoint_bottleneck n).1 (endpoint_bottleneck n).2
#print axioms endpoint_interval
#print axioms endpoint_attained
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability12
