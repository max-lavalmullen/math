import MathProofs.CorrelationGapBlockStabilityLarge04
import MathProofs.CorrelationGapBlockRayEndpoint
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability04
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def endpointWeights:Fin 4→ZP:=![[1806816, 1296036, 309876, 24696], [321708, 230985, 55281, 4410], [33132000, 31896180, 11514330, 1847286, 111132], [140370912, 134374644, 48236850, 7695702, 460404]]
def endpointCramers:Fin 4→ZP:=![[60099996, 57047049, 20304807, 3211866, 190512, 0], [-52896, -38520, -9348, -756, 0, 0], [-88083900, -84089961, -30103533, -4789638, -285768, 0], [86580612, 83014047, 29846853, 4769226, 285768, 0]]
def endpointIndex:Fin 4:=0
theorem endpoint_weight_eval (n:ℕ)(i:Fin 4):
    evaluate (endpointWeights i) n=wRaw n i:=by
  fin_cases i <;> simp [endpointWeights,evaluate,wRaw,Case04.weights] <;> push_cast <;> ring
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability04
