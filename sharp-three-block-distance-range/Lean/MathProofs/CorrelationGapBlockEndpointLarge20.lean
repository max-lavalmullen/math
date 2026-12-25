import MathProofs.CorrelationGapBlockStabilityLarge20
import MathProofs.CorrelationGapBlockRayEndpoint
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability20
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def endpointWeights:Fin 4→ZP:=![[8241992, 3564708, 513912, 24696], [1480276, 639007, 91947, 4410], [259158760, 149176792, 32200542, 3089142, 111132], [1067846336, 615503296, 133039488, 12780432, 460404]]
def endpointCramers:Fin 4→ZP:=![[438474654, 253228621, 54840711, 5278392, 190512, 0], [253596, 109497, 15759, 756, 0, 0], [668749634, 384607739, 82946697, 7950474, 285768, 0], [-661902096, -381651256, -82521204, -7930062, -285768, 0]]
def endpointIndex:Fin 4:=0
theorem endpoint_weight_eval (n:ℕ)(i:Fin 4):
    evaluate (endpointWeights i) n=wRaw n i:=by
  fin_cases i <;> simp [endpointWeights,evaluate,wRaw,Case20.weights] <;> push_cast <;> ring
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
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability20
