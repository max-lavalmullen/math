import MathProofs.CorrelationGapBlockStabilityFinite046
import MathProofs.CorrelationGapBlockEndpointCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite046
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def supportMask:Fin 16→Bool:=![false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false]
def endpointG:Fin 16→ℤ:=![145728,145728,145728,145728,145728,145728,145728,145728,145728,1808478,145728,145728,145728,145728,145728,145728]
def endpointB:Fin 16→ℤ:=![0,0,0,0,0,0,0,0,0,65170,0,0,0,0,0,0]
def endpointD:Fin 16→ℤ:=![329,329,329,329,329,329,329,329,329,17721,329,329,329,329,329,329]
def nextIndex:Fin 4:=⟨0,by decide⟩
def nextGamma:ℝ:=(3241/276695694)
def nextBeta:ℝ:=(32585/17721)
def otherK:ℝ:=(4048/79623593)
def endpointQ:Fin 16→PCoeff:=![⟨[73822999536000],[-3745484297280],[47502227520],[126960273792],[6826190976]⟩,⟨[73822872864420],[-3745480564446],[47500330506],[126962109612],[6826190976]⟩,⟨[73822306662000],[-3745453828590],[47501901810],[126959594736],[6826190976]⟩,⟨[73822179990420],[-3745450095756],[47500004796],[126961430556],[6826190976]⟩,⟨[73628285159052],[-3739840858290],[47485541298],[126884949900],[6826190976]⟩,⟨[73628158487472],[-3739837125456],[47483644284],[126886785720],[6826190976]⟩,⟨[73627592285052],[-3739810389600],[47485215588],[126884270844],[6826190976]⟩,⟨[73627465613472],[-3739806656766],[47483318574],[126886106664],[6826190976]⟩,⟨[74015667009180],[-3751161937794],[47521136466],[127034440920],[6826190976]⟩,⟨[926523555393600],[-46787278238760],[590604733848],[1579483291644],[84712726476]⟩,⟨[74014974135180],[-3751131469104],[47520810756],[127033761864],[6826190976]⟩,⟨[74014847463600],[-3751127736270],[47518913742],[127035597684],[6826190976]⟩,⟨[73820952632232],[-3745518498804],[47504450244],[126959117028],[6826190976]⟩,⟨[73820825960652],[-3745514765970],[47502553230],[126960952848],[6826190976]⟩,⟨[73820259758232],[-3745488030114],[47504124534],[126958437972],[6826190976]⟩,⟨[73820133086652],[-3745484297280],[47502227520],[126960273792],[6826190976]⟩]
theorem endpointQ_eq (u:Fin 16):pEndpointCoeff ppCoeff AP (const (endpointG u)) (const (endpointB u)) (const (endpointD u)) (maskSign u) nextIndex=endpointQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem endpoint_checks (u:Fin 16):let Q:=endpointQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 46 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 46) pRoots=true:=by
  fin_cases u <;> decide
theorem endpoint_grid (u:Fin 16)(x:SortedGrid 46)(out:∀i,x≠c i):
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
theorem endpoint_dual_masks (u:Fin 16)(x:SortedGrid 46)(out:∀i,x≠c i):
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
theorem endpoint_next_upper (q:Law (Ground 3 46))(hq:IsPI q (fun _=>1/3))
    (near:otherK*(coeff.e*(46:ℝ)^3*(threeOpt 46-expect q coverage))≤
      nextGamma*(coeff.e*(46:ℝ)^3*(threeOpt 46-expect q coverage))+nextBeta*w nextIndex):
    tvDistance (gridProb q) (basisMass c w)≤
      nextGamma*(coeff.e*(46:ℝ)^3*(threeOpt 46-expect q coverage))+nextBeta*w nextIndex:=by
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
def nextTriple:Triple:=(15, 16, 16)
def nextPoint:SortedGrid 46:=tripleToGrid nextTriple (by decide) (by decide)
def nextFeature:Fin 4→ZP:=pFeature [15] [16] [16]
theorem next_feature:(fun k=>evaluate (nextFeature k) 0)=gridFeature nextPoint:=by
  ext k;fin_cases k <;> norm_num [nextFeature,pFeature,gridFeature,nextPoint,toTriple_tripleToGrid,nextTriple,eval_const,eval_add,eval_mul,eval_sq,evaluate,tripleS,tripleD,tripleC]
theorem next_out (i:Fin 4):nextPoint≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change nextTriple=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [nextTriple,rootsAt] at H
def nextNums:Fin 4→ℤ:=![-2790, 1032, -4241832, 8599896]
def winnerNums:Fin 4→ℤ:=![4578390, -7200, -6573294, 6358410]
theorem next_coord (i:Fin 4):gridCoordinate c nextPoint i=(nextNums i:ℝ)/4356306:=by
  have H:=gridNumerator_eq c det_pos.ne' nextPoint i
  have E:gridNumerator c nextPoint i=nextNums i:=by
    rw [gridNumerator,←matrix_eq,←next_feature,←eval_pCramer,evaluate_zero]
    fin_cases i <;> exact_mod_cast (show eval0 (pCramer AP nextFeature _) = nextNums _ from by decide)
  rw [E,det_eq] at H
  linarith
theorem winner_coord (i:Fin 4):gridCoordinate c vstar i=(winnerNums i:ℝ)/4356306:=by
  have H:=gridNumerator_eq c det_pos.ne' vstar i
  have E:gridNumerator c vstar i=winnerNums i:=by
    rw [gridNumerator,←matrix_eq,←win_feature,←eval_pCramer,evaluate_zero]
    fin_cases i <;> exact_mod_cast (show eval0 (pCramer AP winFeature _) = winnerNums _ from by decide)
  rw [E,det_eq] at H
  linarith
theorem next_residual:gridResidual coeff nextPoint=168584:=by
  norm_num [gridResidual,coeff,integerCoeff,Coeff.R,poly,nextPoint,toTriple_tripleToGrid,nextTriple]
def nextMask:Fin 16:=⟨9,by decide⟩
def nextSigns:Fin 4→Bool:=![true,false,false,true]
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
def nextGapStart:ℝ:=(1513400/1641)
def nextGapEnd:ℝ:=(305747661800/331242771)
theorem endpoint_next_exact (G:ℝ)(hG:nextGapStart≤G)(hG':G≤nextGapEnd):
    (∀q:Law (Ground 3 46),IsPI q (fun _=>1/3)→
      coeff.e*(46:ℝ)^3*(threeOpt 46-expect q coverage)=G→
      tvDistance (gridProb q) (basisMass c w)≤nextGamma*G+nextBeta*w nextIndex)∧
    ∃q:Law (Ground 3 46),IsPI q (fun _=>1/3)∧
      coeff.e*(46:ℝ)^3*(threeOpt 46-expect q coverage)=G∧
      tvDistance (gridProb q) (basisMass c w)=nextGamma*G+nextBeta*w nextIndex:=by
  have near:otherK*G≤nextGamma*G+nextBeta*w nextIndex:=by
    norm_num [otherK,nextGamma,nextBeta,w,weights,nextIndex,nextGapStart,nextGapEnd] at *
    linarith
  have up:∀q:Law (Ground 3 46),IsPI q (fun _=>1/3)→
      coeff.e*(46:ℝ)^3*(threeOpt 46-expect q coverage)=G→
      tvDistance (gridProb q) (basisMass c w)≤nextGamma*G+nextBeta*w nextIndex:=by
    intro q hq h
    have H:=endpoint_next_upper q hq (by rw [h];exact near)
    rw [h] at H
    exact H
  refine ⟨up,?_⟩
  let r:ℝ:=(G-nextGapStart)/(92231898/547)
  let t:ℝ:=(92/4923)-r*(-1/1641)
  have hr:0≤r:=by unfold r;apply div_nonneg (sub_nonneg.mpr hG);norm_num
  have hr':r≤(12107200/2586012313197):=by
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
  have GE:coeff.e*(46:ℝ)^3*(threeOpt 46-expect q coverage)=G:=by
    change coeff.e*(↑(46:ℕ):ℝ)^3*(threeOpt 46-expect q coverage)=G
    rw [E,←pstar_eval,pstar_exact,next_residual]
    unfold t r
    norm_num [nextGapStart]
    ring
  refine ⟨q,hq,GE,le_antisymm (up q hq GE) ?_⟩
  rw [winner_signed,next_signed,←pstar_eval,pstar_exact,next_residual,winner_coord,next_coord] at H
  have F:t*(nextGamma*49350+nextBeta*((winnerNums nextIndex:ℝ)/4356306))+r*(nextGamma*168584+nextBeta*((nextNums nextIndex:ℝ)/4356306))=nextGamma*G+nextBeta*w nextIndex:=by
    unfold t r
    norm_num [winnerNums,nextNums,nextIndex,nextGamma,nextBeta,nextGapStart,w,weights]
    ring
  rw [F] at H
  exact H
#print axioms endpoint_next_exact
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite046
