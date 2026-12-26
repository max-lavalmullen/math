import MathProofs.CorrelationGapBlockStabilityFinite029
import MathProofs.CorrelationGapBlockEndpointCertificate
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite029
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def supportMask:Fin 16→Bool:=![false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false]
def endpointG:Fin 16→ℤ:=![679644,679644,679644,679644,679644,679644,679644,536196,679644,679644,679644,679644,679644,679644,679644,679644]
def endpointB:Fin 16→ℤ:=![0,0,0,0,0,0,0,143112,0,0,0,0,0,0,0,0]
def endpointD:Fin 16→ℤ:=![1679,1679,1679,1679,1679,1679,1679,28915,1679,1679,1679,1679,1679,1679,1679,1679]
def nextIndex:Fin 4:=⟨0,by decide⟩
def nextGamma:ℝ:=(44683/3430186450)
def nextBeta:ℝ:=(71556/28915)
def otherK:ℝ:=(56637/199179770)
def endpointQ:Fin 16→PCoeff:=![⟨[105852293183700],[-8638660598148],[176182754832],[469440305460],[40313083860]⟩,⟨[105852296105160],[-8638660534346],[176178923354],[469444133580],[40313083860]⟩,⟨[105851726017500],[-8638620785700],[176182069800],[469438895100],[40313083860]⟩,⟨[105851728938960],[-8638620721898],[176178238322],[469442723220],[40313083860]⟩,⟨[105750071298300],[-8633961574132],[176158348888],[469343192100],[40313083860]⟩,⟨[105750074219760],[-8633961510330],[176154517410],[469347020220],[40313083860]⟩,⟨[105749504132100],[-8633921761684],[176157663856],[469341781740],[40313083860]⟩,⟨[81740482086960],[-6733746644850],[138662217690],[368564666460],[31804465740]⟩,⟨[105952689156600],[-8643399498414],[176211677286],[469535001060],[40313083860]⟩,⟨[105952692078060],[-8643399434612],[176207845808],[469538829180],[40313083860]⟩,⟨[105952121990400],[-8643359685966],[176210992254],[469533590700],[40313083860]⟩,⟨[105952124911860],[-8643359622164],[176207160776],[469537418820],[40313083860]⟩,⟨[105850467271200],[-8638700474398],[176187271342],[469437887700],[40313083860]⟩,⟨[105850470192660],[-8638700410596],[176183439864],[469441715820],[40313083860]⟩,⟨[105849900105000],[-8638660661950],[176186586310],[469436477340],[40313083860]⟩,⟨[105849903026460],[-8638660598148],[176182754832],[469440305460],[40313083860]⟩]
theorem endpointQ_eq (u:Fin 16):pEndpointCoeff ppCoeff AP (const (endpointG u)) (const (endpointB u)) (const (endpointD u)) (maskSign u) nextIndex=endpointQ u:=by
  fin_cases u <;> congr 1 <;> decide
theorem endpoint_checks (u:Fin 16):let Q:=endpointQ u;
    2*eval0 Q.c-eval0 Q.d<0 ∧ excludedFiniteCheck 29 (eval0 Q.a) (eval0 Q.b) (eval0 Q.c) (eval0 Q.d) (eval0 Q.e) roots ∧
    pNeighborCheck Q (const 29) pRoots=true:=by
  fin_cases u <;> decide
theorem endpoint_grid (u:Fin 16)(x:SortedGrid 29)(out:∀i,x≠c i):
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
theorem endpoint_dual_masks (u:Fin 16)(x:SortedGrid 29)(out:∀i,x≠c i):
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
theorem endpoint_next_upper (q:Law (Ground 3 29))(hq:IsPI q (fun _=>1/3))
    (near:otherK*(coeff.e*(29:ℝ)^3*(threeOpt 29-expect q coverage))≤
      nextGamma*(coeff.e*(29:ℝ)^3*(threeOpt 29-expect q coverage))+nextBeta*w nextIndex):
    tvDistance (gridProb q) (basisMass c w)≤
      nextGamma*(coeff.e*(29:ℝ)^3*(threeOpt 29-expect q coverage))+nextBeta*w nextIndex:=by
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
def nextTriple:Triple:=(9, 9, 9)
def nextPoint:SortedGrid 29:=tripleToGrid nextTriple (by decide) (by decide)
def nextFeature:Fin 4→ZP:=pFeature [9] [9] [9]
theorem next_feature:(fun k=>evaluate (nextFeature k) 0)=gridFeature nextPoint:=by
  ext k;fin_cases k <;> norm_num [nextFeature,pFeature,gridFeature,nextPoint,toTriple_tripleToGrid,nextTriple,eval_const,eval_add,eval_mul,eval_sq,evaluate,tripleS,tripleD,tripleC]
theorem next_out (i:Fin 4):nextPoint≠c i:=by
  intro E
  have H:=congrArg toTriple E
  change nextTriple=toTriple (c i) at H
  rw [c_triple] at H
  fin_cases i <;> norm_num [nextTriple,rootsAt] at H
def nextNums:Fin 4→ℤ:=![-1140, 420, 1452480, -739980]
def winnerNums:Fin 4→ℤ:=![655890, 1860, 1043220, -989190]
theorem next_coord (i:Fin 4):gridCoordinate c nextPoint i=(nextNums i:ℝ)/711780:=by
  have H:=gridNumerator_eq c det_pos.ne' nextPoint i
  have E:gridNumerator c nextPoint i=nextNums i:=by
    rw [gridNumerator,←matrix_eq,←next_feature,←eval_pCramer,evaluate_zero]
    fin_cases i <;> exact_mod_cast (show eval0 (pCramer AP nextFeature _) = nextNums _ from by decide)
  rw [E,det_eq] at H
  linarith
theorem winner_coord (i:Fin 4):gridCoordinate c vstar i=(winnerNums i:ℝ)/711780:=by
  have H:=gridNumerator_eq c det_pos.ne' vstar i
  have E:gridNumerator c vstar i=winnerNums i:=by
    rw [gridNumerator,←matrix_eq,←win_feature,←eval_pCramer,evaluate_zero]
    fin_cases i <;> exact_mod_cast (show eval0 (pCramer AP winFeature _) = winnerNums _ from by decide)
  rw [E,det_eq] at H
  linarith
theorem next_residual:gridResidual coeff nextPoint=156880:=by
  norm_num [gridResidual,coeff,integerCoeff,Coeff.R,poly,nextPoint,toTriple_tripleToGrid,nextTriple]
def nextMask:Fin 16:=⟨7,by decide⟩
def nextSigns:Fin 4→Bool:=![true,true,true,false]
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
def nextGapStart:ℝ:=(52683662/196767)
def nextGapEnd:ℝ:=(628305353012/2343954147)
theorem endpoint_next_exact (G:ℝ)(hG:nextGapStart≤G)(hG':G≤nextGapEnd):
    (∀q:Law (Ground 3 29),IsPI q (fun _=>1/3)→
      coeff.e*(29:ℝ)^3*(threeOpt 29-expect q coverage)=G→
      tvDistance (gridProb q) (basisMass c w)≤nextGamma*G+nextBeta*w nextIndex)∧
    ∃q:Law (Ground 3 29),IsPI q (fun _=>1/3)∧
      coeff.e*(29:ℝ)^3*(threeOpt 29-expect q coverage)=G∧
      tvDistance (gridProb q) (basisMass c w)=nextGamma*G+nextBeta*w nextIndex:=by
  have near:otherK*G≤nextGamma*G+nextBeta*w nextIndex:=by
    norm_num [otherK,nextGamma,nextBeta,w,weights,nextIndex,nextGapStart,nextGapEnd] at *
    linarith
  have up:∀q:Law (Ground 3 29),IsPI q (fun _=>1/3)→
      coeff.e*(29:ℝ)^3*(threeOpt 29-expect q coverage)=G→
      tvDistance (gridProb q) (basisMass c w)≤nextGamma*G+nextBeta*w nextIndex:=by
    intro q hq h
    have H:=endpoint_next_upper q hq (by rw [h];exact near)
    rw [h] at H
    exact H
  refine ⟨up,?_⟩
  let r:ℝ:=(G-nextGapStart)/(3430186450/21863)
  let t:ℝ:=(31378/983835)-r*(-38/21863)
  have hr:0≤r:=by unfold r;apply div_nonneg (sub_nonneg.mpr hG);norm_num
  have hr':r≤(816596761/417094920687915):=by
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
  have GE:coeff.e*(29:ℝ)^3*(threeOpt 29-expect q coverage)=G:=by
    change coeff.e*(↑(29:ℕ):ℝ)^3*(threeOpt 29-expect q coverage)=G
    rw [E,←pstar_eval,pstar_exact,next_residual]
    unfold t r
    norm_num [nextGapStart]
    ring
  refine ⟨q,hq,GE,le_antisymm (up q hq GE) ?_⟩
  rw [winner_signed,next_signed,←pstar_eval,pstar_exact,next_residual,winner_coord,next_coord] at H
  have F:t*(nextGamma*8395+nextBeta*((winnerNums nextIndex:ℝ)/711780))+r*(nextGamma*156880+nextBeta*((nextNums nextIndex:ℝ)/711780))=nextGamma*G+nextBeta*w nextIndex:=by
    unfold t r
    norm_num [winnerNums,nextNums,nextIndex,nextGamma,nextBeta,nextGapStart,w,weights]
    ring
  rw [F] at H
  exact H
#print axioms endpoint_next_exact
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Finite029
