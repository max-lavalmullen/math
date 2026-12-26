import MathProofs.CorrelationGapBlockStabilityFinite003
import MathProofs.CorrelationGapBlockEndpointCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite003
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def supportMask:Fin 16→Bool:=![false,false,false,false,false,false,true,false,false,false,false,false,false,false,true,false]
def endpointG:Fin 16→ℤ:=![432,432,432,432,432,432,72,432,432,432,432,432,432,432,72,432]
def endpointB:Fin 16→ℤ:=![0,0,0,0,0,0,4,0,0,0,0,0,0,0,4,0]
def endpointD:Fin 16→ℤ:=![11,11,11,11,11,11,3,11,11,11,11,11,11,11,3,11]
def nextIndex:Fin 4:=⟨1,by decide⟩
def nextGamma:ℝ:=(2/21)
def nextBeta:ℝ:=(2/3)
def otherK:ℝ:=(12/77)
def endpointQ:Fin 16→PCoeff:=![⟨[23328],[-19440],[3888],[10800],[9072]⟩,⟨[28080],[-21552],[3756],[11460],[9072]⟩,⟨[12636],[-14688],[3492],[10008],[9072]⟩,⟨[17388],[-16800],[3360],[10668],[9072]⟩,⟨[26892],[-22410],[4482],[11064],[9072]⟩,⟨[31644],[-24522],[4350],[11724],[9072]⟩,⟨[3888],[-3618],[774],[1800],[1512]⟩,⟨[20952],[-19770],[3954],[10932],[9072]⟩,⟨[22932],[-19110],[3822],[10668],[9072]⟩,⟨[27684],[-21222],[3690],[11328],[9072]⟩,⟨[12240],[-14358],[3426],[9876],[9072]⟩,⟨[16992],[-16470],[3294],[10536],[9072]⟩,⟨[26496],[-22080],[4416],[10932],[9072]⟩,⟨[31248],[-24192],[4284],[11592],[9072]⟩,⟨[3780],[-3528],[756],[1764],[1512]⟩,⟨[20556],[-19440],[3888],[10800],[9072]⟩]
theorem endpointQ_eq (u:Fin 16):pEndpointCoeff ppCoeff AP (const (endpointG u)) (const (endpointB u)) (const (endpointD u)) (maskSign u) nextIndex=endpointQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem endpoint_checks (u:Fin 16):let Q:=endpointQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 3 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 3) pRoots=true:=by
  fin_cases u <;> decide
theorem endpoint_grid (u:Fin 16)(x:SortedGrid 3)(out:∀i,x≠c i):
    0≤(evalCoeff (pEndpointCoeff ppCoeff AP (const (endpointG u)) (const (endpointB u)) (const (endpointD u)) (maskSign u) nextIndex) 0).R
       (toTriple x).1 (toTriple x).2.1 (toTriple x).2.2:=by
  rw [endpointQ_eq]
  have hF:¬forbiddenTypes roots (toTriple x):=by
    intro N
    unfold forbiddenTypes sortOfTriple at N
    rw [sort_triple_eq (toTriple_sorted x).1 (toTriple_sorted x).2] at N
    obtain ⟨i,E⟩:=List.mem_ofFn.mp N
    apply out i
    apply toTriple_injective
    rw [c_triple]
    exact E.symm
  have H:=endpoint_checks u
  exact finitePoly_grid H.1 H.2.1 H.2.2 root_lists_eval.1 root_lists_eval.2.1 root_lists_eval.2.2
    _ _ _ (toTriple_le x).1 (toTriple_le x).2.1 (toTriple_le x).2.2 hF
theorem endpoint_dual_masks (u:Fin 16)(x:SortedGrid 3)(out:∀i,x≠c i):
    signedReward c (gridCoordinate c) (fun i=>signReal (maskSign u i)) x≤
      (if supportMask u then nextGamma else otherK)*gridResidual coeff x+
      (if supportMask u then nextBeta else 0)*gridCoordinate c x nextIndex:=by
  rw [←coeff_eq]
  apply endpoint_cert_to_reward c x out det_pos ppCoeff AP (const (endpointG u)) (const (endpointB u)) (const (endpointD u))
      (maskSign u) nextIndex 0 matrix_eq
  · rw [eval_const]
    fin_cases u <;> norm_num [endpointD]
  · rw [eval_const,eval_const,det_eq]
    fin_cases u <;> norm_num [endpointG,endpointD,supportMask,nextGamma,otherK]
  · rw [eval_const,eval_const]
    fin_cases u <;> norm_num [endpointB,endpointD,supportMask,nextBeta]
  · exact endpoint_grid u x out
theorem endpoint_next_upper (q:Law (Ground 3 3))(hq:IsPI q (fun _=>1/3))
    (near:otherK*(coeff.e*(3:ℝ)^3*(threeOpt 3-expect q coverage))≤
      nextGamma*(coeff.e*(3:ℝ)^3*(threeOpt 3-expect q coverage))+nextBeta*w nextIndex):
    tvDistance (gridProb q) (basisMass c w)≤
      nextGamma*(coeff.e*(3:ℝ)^3*(threeOpt 3-expect q coverage))+nextBeta*w nextIndex:=by
  apply signed_grid_local_envelope (by decide) c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) coeff epos optimum
    (panelGrid_zero counts mass.count_le zero) nextIndex nextGamma nextBeta otherK
    (by norm_num [nextBeta]) _ q hq near
  intro σ
  obtain ⟨u,rfl⟩:=maskSign_surj σ
  cases h:supportMask u
  · right
    intro x hx
    simpa [h] using endpoint_dual_masks u x hx
  · left
    intro x hx
    simpa [h] using endpoint_dual_masks u x hx
#print axioms endpoint_dual_masks
#print axioms endpoint_next_upper
def nextTriple:Triple:=(1, 1, 2)
def nextPoint:SortedGrid 3:=tripleToGrid nextTriple (by decide) (by decide)
def nextFeature:Fin 4→ZP:=pFeature [1] [1] [2]
theorem next_feature:(fun k=>evaluate (nextFeature k) 0)=gridFeature nextPoint:=by
  ext k;fin_cases k <;> norm_num [nextFeature,pFeature,gridFeature,nextPoint,toTriple_tripleToGrid,nextTriple,eval_const,eval_add,eval_mul,eval_sq,evaluate,tripleS,tripleD,tripleC]
theorem next_out (i:Fin 4):nextPoint≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change nextTriple=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [nextTriple,rootsAt] at H
def nextNums:Fin 4→ℤ:=![54, -90, 156, 6]
def winnerNums:Fin 4→ℤ:=![-42, 126, 42, 0]
theorem next_coord (i:Fin 4):gridCoordinate c nextPoint i=(nextNums i:ℝ)/126:=by
  have H:=gridNumerator_eq c det_pos.ne' nextPoint i
  have E:gridNumerator c nextPoint i=nextNums i:=by
    rw [gridNumerator,←matrix_eq,←next_feature,←eval_pCramer,evaluate_zero]
    fin_cases i <;> exact_mod_cast (show eval0 (pCramer AP nextFeature _) = nextNums _ from by decide)
  rw [E,det_eq] at H
  linarith
theorem winner_coord (i:Fin 4):gridCoordinate c vstar i=(winnerNums i:ℝ)/126:=by
  have H:=gridNumerator_eq c det_pos.ne' vstar i
  have E:gridNumerator c vstar i=winnerNums i:=by
    rw [gridNumerator,←matrix_eq,←win_feature,←eval_pCramer,evaluate_zero]
    fin_cases i <;> exact_mod_cast (show eval0 (pCramer AP winFeature _) = winnerNums _ from by decide)
  rw [E,det_eq] at H
  linarith
theorem next_residual:gridResidual coeff nextPoint=11:=by
  norm_num [gridResidual,coeff,integerCoeff,Coeff.R,poly,nextPoint,toTriple_tripleToGrid,nextTriple]
def nextMask:Fin 16:=⟨14,by decide⟩
def nextSigns:Fin 4→Bool:=![false,true,true,true]
theorem next_signs:maskSign nextMask=nextSigns:=by funext i;fin_cases i <;> decide
theorem winner_signed:
    signedReward c (gridCoordinate c) (fun i=>signReal (maskSign nextMask i)) vstar=
    nextGamma*gridResidual coeff vstar+nextBeta*gridCoordinate c vstar nextIndex:=by
  rw [signedReward,if_neg (fun E=>E.elim (fun i h=>win_out i h)),←pstar_eval,pstar_exact]
  simp_rw [winner_coord,next_signs]
  norm_num [nextGamma,nextBeta,nextSigns,nextIndex,signReal,winnerNums,Fin.sum_univ_succ]
theorem next_signed:
    signedReward c (gridCoordinate c) (fun i=>signReal (maskSign nextMask i)) nextPoint=
    nextGamma*gridResidual coeff nextPoint+nextBeta*gridCoordinate c nextPoint nextIndex:=by
  rw [signedReward,if_neg (fun E=>E.elim (fun i h=>next_out i h)),next_residual]
  simp_rw [next_coord,next_signs]
  norm_num [nextGamma,nextBeta,nextSigns,nextIndex,signReal,nextNums,Fin.sum_univ_succ]
def nextGapStart:ℝ:=(2/1)
def nextGapEnd:ℝ:=(22/7)
theorem endpoint_next_exact (G:ℝ)(hG:nextGapStart≤G)(hG':G≤nextGapEnd):
    (∀q:Law (Ground 3 3),IsPI q (fun _=>1/3)→
      coeff.e*(3:ℝ)^3*(threeOpt 3-expect q coverage)=G→
      tvDistance (gridProb q) (basisMass c w)≤nextGamma*G+nextBeta*w nextIndex)∧
    ∃q:Law (Ground 3 3),IsPI q (fun _=>1/3)∧
      coeff.e*(3:ℝ)^3*(threeOpt 3-expect q coverage)=G∧
      tvDistance (gridProb q) (basisMass c w)=nextGamma*G+nextBeta*w nextIndex:=by
  have near:otherK*G≤nextGamma*G+nextBeta*w nextIndex:=by
    norm_num [otherK,nextGamma,nextBeta,w,weights,nextIndex,nextGapStart,nextGapEnd] at *
    linarith
  have up:∀q:Law (Ground 3 3),IsPI q (fun _=>1/3)→
      coeff.e*(3:ℝ)^3*(threeOpt 3-expect q coverage)=G→
      tvDistance (gridProb q) (basisMass c w)≤nextGamma*G+nextBeta*w nextIndex:=by
    intro q hq h
    have H:=endpoint_next_upper q hq (by rw [h];exact near)
    rw [h] at H
    exact H
  refine ⟨up,?_⟩
  let r:ℝ:=(G-nextGapStart)/(16/1)
  let t:ℝ:=(2/7)-r*(-5/7)
  have hr:0≤r:=by unfold r;apply div_nonneg (sub_nonneg.mpr hG);norm_num
  have hr':r≤(1/14):=by
    unfold r
    norm_num [nextGapStart,nextGapEnd] at *
    linarith
  have ht:0≤t:=by unfold t;norm_num at *;linarith
  have Hw:∀i,0≤w i-t*gridCoordinate c vstar i-r*gridCoordinate c nextPoint i:=by
    intro i
    rw [winner_coord,next_coord]
    fin_cases i <;> norm_num [w,weights,winnerNums,nextNums,t] <;> linarith
  obtain ⟨q,hq,E,H⟩:=signed_grid_twoRay_witness (by decide) c c_inj det_pos w
    (by rw [c,panelGrid_matrix];exact normalizedWeights_vecMul mass) coeff epos optimum
    (panelGrid_zero counts mass.count_le zero) vstar nextPoint t r ht hr Hw (maskSign nextMask)
  have GE:coeff.e*(3:ℝ)^3*(threeOpt 3-expect q coverage)=G:=by
    change coeff.e*(↑(3:ℕ):ℝ)^3*(threeOpt 3-expect q coverage)=G
    rw [E,←pstar_eval,pstar_exact,next_residual]
    unfold t r
    norm_num [nextGapStart]
    ring
  refine ⟨q,hq,GE,le_antisymm (up q hq GE) ?_⟩
  rw [winner_signed,next_signed,←pstar_eval,pstar_exact,next_residual,winner_coord,next_coord] at H
  have F:t*(nextGamma*7+nextBeta*((winnerNums nextIndex:ℝ)/126))+r*(nextGamma*11+nextBeta*((nextNums nextIndex:ℝ)/126))=nextGamma*G+nextBeta*w nextIndex:=by
    unfold t r
    norm_num [winnerNums,nextNums,nextIndex,nextGamma,nextBeta,nextGapStart,w,weights]
    ring
  rw [F] at H
  exact H
#print axioms endpoint_next_exact
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite003
