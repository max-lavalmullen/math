import MathProofs.CorrelationGapBlockEndpointNextLarge05
import MathProofs.CorrelationGapBlockEndpointLarge05
import MathProofs.CorrelationGapBlockEndpointNextAlgebra
namespace MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability05
open MathProofs.CorrelationGapBlock
open MathProofs.CorrelationGapFinite
open MathProofs.CorrelationGapBlockGridReduction
open Matrix
open Finset hiding expect
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def activeMask:Fin 16:=⟨10,by decide⟩
def inactiveMask:Fin 16:=⟨0,by decide⟩
theorem active_mask_iff (u:Fin 16):supportMask u=true↔u=activeMask:=by
  fin_cases u <;> decide
theorem next_index_eq:nextIndex=endpointIndex:=by decide
def nextGamma (n:ℕ):ℝ:=evaluate (nextG activeMask) n/(2*(gridMatrix (c n)).det*evaluate (nextD activeMask) n)
def nextBeta (n:ℕ):ℝ:=evaluate (nextB activeMask) n/(2*evaluate (nextD activeMask) n)
def otherK (n:ℕ):ℝ:=evaluate (nextG inactiveMask) n/(2*(gridMatrix (c n)).det*evaluate (nextD inactiveMask) n)
theorem nextD_pos (n:ℕ)(u:Fin 16):0<evaluate (nextD u) n:=by
  apply evaluate_positive _ _ (by positivity)
  fin_cases u <;> decide
theorem nextBeta_pos (n:ℕ):0<nextBeta n:=by
  unfold nextBeta
  exact div_pos (evaluate_positive _ _ (by positivity) (by decide)) (by have H:=nextD_pos n activeMask;positivity)
theorem next_det_pos (n:ℕ):0<(gridMatrix (c n)).det:=by rw [c_det];exact z_epos n
theorem next_mask_bound (n:ℕ)(u:Fin 16)(x:SortedGrid (L n))(out:∀i,x≠c n i):
    signedReward (c n) (gridCoordinate (c n)) (fun i=>signReal (maskSign u i)) x≤
      (if supportMask u then nextGamma n else otherK n)*gridResidual (z n) x+
      (if supportMask u then nextBeta n else 0)*gridCoordinate (c n) x nextIndex:=by
  rw [←coeff_eq n]
  apply endpoint_cert_to_reward (c n) x out (next_det_pos n) p AP (nextG u) (nextB u) (nextD u)
    (maskSign u) nextIndex n (matrix_eq n)
  · exact nextD_pos n u
  · have D:=next_det_pos n
    have H:=nextD_pos n u
    by_cases M:supportMask u=true
    · obtain rfl: u=activeMask:=(active_mask_iff u).mp M
      rw [if_pos M]
      unfold nextGamma
      field_simp [D.ne',H.ne'] <;> ring
    · have M':supportMask u=false:=by cases X:supportMask u <;> simp_all
      have A:nextG u=nextG inactiveMask:=by unfold nextG;rw [if_neg M,if_neg (by decide:¬supportMask inactiveMask=true)]
      have B:nextD u=nextD inactiveMask:=by unfold nextD;rw [if_neg M,if_neg (by decide:¬supportMask inactiveMask=true)]
      rw [if_neg M,A,B]
      unfold otherK
      rw [B] at H
      field_simp [D.ne',H.ne'] <;> ring
  · have H:=nextD_pos n u
    by_cases M:supportMask u=true
    · obtain rfl: u=activeMask:=(active_mask_iff u).mp M
      rw [if_pos M]
      unfold nextBeta
      field_simp [H.ne'] <;> ring
    · have M':supportMask u=false:=by cases X:supportMask u <;> simp_all
      simp [M',nextB,evaluate]
  · exact next_signed_grid n u x out
theorem next_mask_cases (n:ℕ)(σ:Fin 4→Bool):
    (∀x,(∀i,x≠c n i)→signedReward (c n) (gridCoordinate (c n)) (fun i=>signReal (σ i)) x≤
      nextGamma n*gridResidual (z n) x+nextBeta n*gridCoordinate (c n) x nextIndex)∨
    (∀x,(∀i,x≠c n i)→signedReward (c n) (gridCoordinate (c n)) (fun i=>signReal (σ i)) x≤
      otherK n*gridResidual (z n) x):=by
  obtain ⟨u,rfl⟩:=maskSign_surj σ
  cases h:supportMask u
  · right
    intro x hx
    simpa [h] using next_mask_bound n u x hx
  · left
    intro x hx
    simpa [h] using next_mask_bound n u x hx

def nextTriple (n:ℕ):Triple:=(88+21*n,89+21*n,89+21*n)
theorem next_sorted (n:ℕ):(nextTriple n).1≤(nextTriple n).2.1∧(nextTriple n).2.1≤(nextTriple n).2.2:=by simp [nextTriple] <;> omega
theorem next_le (n:ℕ):(nextTriple n).1≤L n∧(nextTriple n).2.1≤L n∧(nextTriple n).2.2≤L n:=by simp [nextTriple,L] <;> omega
def nextPoint (n:ℕ):SortedGrid (L n):=tripleToGrid (nextTriple n) (next_le n) (next_sorted n)
theorem next_out (n:ℕ)(i:Fin 4):nextPoint n≠c n i:=by
  intro E
  have H:=congrArg toTriple E
  change nextTriple n=toTriple (c n i) at H
  rw [c_triple] at H
  fin_cases i <;> simp [nextTriple,rootsAt,L,M,J] at H <;> omega
def next0:ZP:=[88, 21]
def next1:ZP:=[89, 21]
def next2:ZP:=[89, 21]
def nextFeature:Fin 4→ZP:=pFeature next0 next1 next2
theorem next_eval (n:ℕ):evalPT (next0,next1,next2) n=castTriple (nextTriple n):=by
  simp [evalPT,castTriple,next0,next1,next2,nextTriple,evaluate] <;> push_cast <;> ring
theorem next_feature (n:ℕ):(fun k=>evaluate (nextFeature k) n)=gridFeature (nextPoint n):=by
  have A:=congrArg Prod.fst (next_eval n)
  have D:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.1) (next_eval n)
  have C:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.2) (next_eval n)
  change evaluate next0 n=((nextTriple n).1:ℝ) at A
  change evaluate next1 n=((nextTriple n).2.1:ℝ) at D
  change evaluate next2 n=((nextTriple n).2.2:ℝ) at C
  ext k
  fin_cases k <;> simp [nextFeature,pFeature,gridFeature,nextPoint,toTriple_tripleToGrid,eval_const,eval_add,eval_mul,eval_sq,A,D,C,tripleS,tripleD,tripleC]
def nextP:ZP:=pR p next0 next1 next2
def nextNorm:ZP:=pNormNum AP nextFeature (maskSign activeMask)
def nextU:ZP:=pCramer AP nextFeature nextIndex
def nextV:ZP:=pCramer AP winFeature nextIndex
theorem next_p_eval (n:ℕ):evaluate nextP n=gridResidual (z n) (nextPoint n):=by
  have A:=congrArg Prod.fst (next_eval n)
  have D:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.1) (next_eval n)
  have C:=congrArg (fun x:ℝ×ℝ×ℝ=>x.2.2) (next_eval n)
  change evaluate next0 n=((nextTriple n).1:ℝ) at A
  change evaluate next1 n=((nextTriple n).2.1:ℝ) at D
  change evaluate next2 n=((nextTriple n).2.2:ℝ) at C
  rw [nextP,eval_pR,coeff_eq,A,D,C]
  rfl
theorem next_u_eval (n:ℕ):evaluate nextU n=gridNumerator (c n) (nextPoint n) nextIndex:=by
  rw [nextU,eval_pCramer,matrix_eq,next_feature]
  rfl
theorem next_v_eval (n:ℕ):evaluate nextV n=gridNumerator (c n) (vstar n) nextIndex:=by
  rw [nextV,eval_pCramer,matrix_eq,win_feature]
  rfl
theorem next_mask_win:maskSign activeMask=winSign:=by funext i;fin_cases i <;> decide
theorem signed_num_eval (n:ℕ)(x:SortedGrid (L n))(out:∀i,x≠c n i)
    (f:Fin 4→ZP)(E:(fun k=>evaluate (f k) n)=gridFeature x):
    evaluate (pNormNum AP f (maskSign activeMask)) n=
      2*(gridMatrix (c n)).det*signedReward (c n) (gridCoordinate (c n)) (fun i=>signReal (maskSign activeMask i)) x:=by
  rw [eval_pNormNum,matrix_eq,E,signedReward,if_neg (fun H=>H.elim (fun i h=>out i h))]
  change (gridMatrix (c n)).det+∑i,signReal (maskSign activeMask i)*gridNumerator (c n) x i=_
  simp_rw [gridNumerator_eq (c n) (next_det_pos n).ne' x,show ∀i,signReal (maskSign activeMask i)*((gridMatrix (c n)).det*gridCoordinate (c n) x i)=
    (gridMatrix (c n)).det*(signReal (maskSign activeMask i)*gridCoordinate (c n) x i) by intros;ring,←mul_sum]
  ring
theorem next_norm_eval (n:ℕ):evaluate nextNorm n=2*(gridMatrix (c n)).det*
    signedReward (c n) (gridCoordinate (c n)) (fun i=>signReal (maskSign activeMask i)) (nextPoint n):=
  signed_num_eval n (nextPoint n) (next_out n) nextFeature (next_feature n)
theorem winner_norm_eval (n:ℕ):evaluate Bpoly n=2*(gridMatrix (c n)).det*
    signedReward (c n) (gridCoordinate (c n)) (fun i=>signReal (maskSign activeMask i)) (vstar n):=by
  rw [Bpoly,←next_mask_win]
  exact signed_num_eval n (vstar n) (win_out n) winFeature (win_feature n)

theorem next_den_eq (n:ℕ):evaluate (nextD activeMask) n=
    evaluate nextP n*evaluate nextV n-evaluate Pstar n*evaluate nextU n:=by
  rw [←eval_mul,←eval_mul,←eval_sub]
  exact equal_eval_of_coeffs _ _ _ (by positivity) (by decide) (by decide)
theorem next_g_eq (n:ℕ):evaluate (nextG activeMask) n=
    evaluate nextNorm n*evaluate nextV n-evaluate Bpoly n*evaluate nextU n:=by
  rw [←eval_mul,←eval_mul,←eval_sub]
  exact equal_eval_of_coeffs _ _ _ (by positivity) (by decide) (by decide)
theorem next_b_eq (n:ℕ):evaluate (nextB activeMask) n=
    evaluate Bpoly n*evaluate nextP n-evaluate nextNorm n*evaluate Pstar n:=by
  rw [←eval_mul,←eval_mul,←eval_sub]
  exact equal_eval_of_coeffs _ _ _ (by positivity) (by decide) (by decide)
theorem next_slack (n:ℕ)(i:Fin 4)(hi:i≠nextIndex):
    0<w n i-endpoint n*gridCoordinate (c n) (vstar n) i:=by
  have H:positive (sub (mul (endpointWeights i) (endpointCramers endpointIndex))
      (mul (endpointWeights endpointIndex) (endpointCramers i)))=true:=by
    fin_cases i <;> first | decide | exact (hi (by decide)).elim
  have E:=evaluate_positive _ (n:ℝ) (by positivity) H
  simp only [eval_sub,eval_mul,endpoint_weight_eval,endpoint_cramer_eval] at E
  have D:=next_det_pos n
  simp_rw [gridNumerator_eq (c n) D.ne' (vstar n)] at E
  have A:= (endpoint_bottleneck n).1
  unfold endpoint
  have F:0<wRaw n i*gridCoordinate (c n) (vstar n) endpointIndex-
        wRaw n endpointIndex*gridCoordinate (c n) (vstar n) i:=by
    apply (mul_pos_iff_of_pos_left D).mp
    nlinarith only [E]
  have R:w n i*gridCoordinate (c n) (vstar n) endpointIndex-
        w n endpointIndex*gridCoordinate (c n) (vstar n) i=
       (wRaw n i*gridCoordinate (c n) (vstar n) endpointIndex-
        wRaw n endpointIndex*gridCoordinate (c n) (vstar n) i)/Wmass n:=by
    unfold w
    field_simp [(Wmass_pos n).ne'] <;> ring
  apply (mul_pos_iff_of_pos_right A).mp
  have E':(w n i-w n endpointIndex/gridCoordinate (c n) (vstar n) endpointIndex*
        gridCoordinate (c n) (vstar n) i)*gridCoordinate (c n) (vstar n) endpointIndex=
      w n i*gridCoordinate (c n) (vstar n) endpointIndex-w n endpointIndex*gridCoordinate (c n) (vstar n) i:=by
    field_simp [A.ne'] <;> ring
  rw [E',R]
  exact div_pos F (Wmass_pos n)

theorem next_v_ratio (n:ℕ):evaluate nextV n/(gridMatrix (c n)).det=
      gridCoordinate (c n) (vstar n) nextIndex:=by
  rw [next_v_eval,gridNumerator_eq (c n) (next_det_pos n).ne']
  field_simp [(next_det_pos n).ne']
theorem next_u_ratio (n:ℕ):evaluate nextU n/(gridMatrix (c n)).det=
      gridCoordinate (c n) (nextPoint n) nextIndex:=by
  rw [next_u_eval,gridNumerator_eq (c n) (next_det_pos n).ne']
  field_simp [(next_det_pos n).ne']
theorem next_affine_values (n:ℕ):
    nextGamma n*gridResidual (z n) (vstar n)+nextBeta n*gridCoordinate (c n) (vstar n) nextIndex=
      evaluate Bpoly n/(2*(gridMatrix (c n)).det) ∧
    nextGamma n*gridResidual (z n) (nextPoint n)+nextBeta n*gridCoordinate (c n) (nextPoint n) nextIndex=
      evaluate nextNorm n/(2*(gridMatrix (c n)).det):=by
  have E:=next_affine_algebra (gridMatrix (c n)).det (evaluate nextV n) (evaluate nextU n)
    (evaluate Pstar n) (evaluate nextP n) (evaluate Bpoly n) (evaluate nextNorm n)
    (evaluate (nextG activeMask) n) (evaluate (nextB activeMask) n) (evaluate (nextD activeMask) n)
    (next_det_pos n) (nextD_pos n activeMask) (next_g_eq n) (next_b_eq n) (next_den_eq n)
  change nextGamma n*evaluate Pstar n+nextBeta n*(evaluate nextV n/(gridMatrix (c n)).det)=_∧
    nextGamma n*evaluate nextP n+nextBeta n*(evaluate nextU n/(gridMatrix (c n)).det)=_ at E
  rw [pstar_eval,next_p_eval,next_v_ratio,next_u_ratio] at E
  exact E
theorem winner_affine (n:ℕ):
    signedReward (c n) (gridCoordinate (c n)) (fun i=>signReal (maskSign activeMask i)) (vstar n)=
    nextGamma n*gridResidual (z n) (vstar n)+nextBeta n*gridCoordinate (c n) (vstar n) nextIndex:=by
  have F:0<2*(gridMatrix (c n)).det:=by have H:=next_det_pos n;positivity
  rw [(next_affine_values n).1,winner_norm_eval]
  field_simp [F.ne',(next_det_pos n).ne']
theorem next_affine (n:ℕ):
    signedReward (c n) (gridCoordinate (c n)) (fun i=>signReal (maskSign activeMask i)) (nextPoint n)=
    nextGamma n*gridResidual (z n) (nextPoint n)+nextBeta n*gridCoordinate (c n) (nextPoint n) nextIndex:=by
  have F:0<2*(gridMatrix (c n)).det:=by have H:=next_det_pos n;positivity
  rw [(next_affine_values n).2,next_norm_eval]
  field_simp [F.ne',(next_det_pos n).ne']
theorem next_bottleneck_pos (n:ℕ):0<gridCoordinate (c n) (vstar n) nextIndex:=by
  rw [next_index_eq]
  exact (endpoint_bottleneck n).1
theorem next_endpoint_pos (n:ℕ):0<endpoint n:=by
  unfold endpoint
  exact div_pos (weights_pos n endpointIndex) (endpoint_bottleneck n).1
theorem next_endpoint_eq (n:ℕ):w n nextIndex=endpoint n*gridCoordinate (c n) (vstar n) nextIndex:=by
  rw [next_index_eq]
  unfold endpoint
  rw [div_mul_cancel₀ _ (endpoint_bottleneck n).1.ne']
theorem next_gap_positive (n:ℕ):0<gridResidual (z n) (nextPoint n)-gridResidual (z n) (vstar n)*
     (gridCoordinate (c n) (nextPoint n) nextIndex/gridCoordinate (c n) (vstar n) nextIndex):=by
  have D:=next_det_pos n
  have A:=next_bottleneck_pos n
  have V:0<evaluate nextV n:=by
    rw [next_v_eval,gridNumerator_eq (c n) D.ne']
    positivity
  have H:=next_gap_slope (evaluate nextV n) (evaluate nextU n) (evaluate Pstar n) (evaluate nextP n)
    (evaluate (nextD activeMask) n) V (nextD_pos n activeMask) (next_den_eq n)
  rw [pstar_eval,next_p_eval,next_v_eval,next_u_eval,gridNumerator_eq (c n) D.ne',gridNumerator_eq (c n) D.ne'] at H
  have E:(gridMatrix (c n)).det*gridCoordinate (c n) (nextPoint n) nextIndex/
      ((gridMatrix (c n)).det*gridCoordinate (c n) (vstar n) nextIndex)=
      gridCoordinate (c n) (nextPoint n) nextIndex/gridCoordinate (c n) (vstar n) nextIndex:=by
    field_simp [D.ne',A.ne'] <;> ring
  rw [E] at H
  exact H
theorem next_other_strict (n:ℕ):
    otherK n*(endpoint n*gridResidual (z n) (vstar n))<
      nextGamma n*(endpoint n*gridResidual (z n) (vstar n))+nextBeta n*w n nextIndex:=by
  have H:positive (sub (mul Bpoly (nextD inactiveMask)) (mul Pstar (nextG inactiveMask)))=true:=by decide
  have E:=evaluate_positive _ (n:ℝ) (by positivity) H
  rw [eval_sub,eval_mul,eval_mul] at E
  have P:0<evaluate Pstar n:=evaluate_positive _ _ (by positivity) winner_cost_positive
  have F:=next_strict_sector (gridMatrix (c n)).det (evaluate Pstar n) (evaluate Bpoly n)
    (evaluate (nextG inactiveMask) n) (evaluate (nextD inactiveMask) n)
    (endpoint n*evaluate Pstar n) (endpoint n) (w n nextIndex) (gridCoordinate (c n) (vstar n) nextIndex)
    (nextGamma n) (nextBeta n) (next_det_pos n) P (nextD_pos n inactiveMask) (next_endpoint_pos n)
    E rfl (next_endpoint_eq n) (by rw [pstar_eval];exact (next_affine_values n).1)
  change otherK n*(endpoint n*evaluate Pstar n)<nextGamma n*(endpoint n*evaluate Pstar n)+nextBeta n*w n nextIndex at F
  rw [pstar_eval] at F
  exact F

theorem next_exact_segment (n:ℕ):
    ∃ε:ℝ,0<ε∧∀ G:ℝ,endpoint n*gridResidual (z n) (vstar n)≤G→
      G≤endpoint n*gridResidual (z n) (vstar n)+ε→
      (∀q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)→
        (z n).e*(L n:ℝ)^3*(threeOpt (L n)-expect q coverage)=G→
        tvDistance (gridProb q) (basisMass (c n) (w n))≤nextGamma n*G+nextBeta n*w n nextIndex)∧
      ∃q:Law (Ground 3 (L n)),IsPI q (fun _=>1/3)∧
        (z n).e*(L n:ℝ)^3*(threeOpt (L n)-expect q coverage)=G∧
        tvDistance (gridProb q) (basisMass (c n) (w n))=nextGamma n*G+nextBeta n*w n nextIndex:=by
  exact signed_grid_next_segment (by unfold L;omega) (c n) (c_inj n) (next_det_pos n)
    (w n) (w_moment n) (z n) (z_epos n) (optimum n)
    (panelGrid_zero (counts n) (counts_bound n) (zero_on_counts n)) nextIndex (nextGamma n) (nextBeta n) (otherK n)
    (nextBeta_pos n).le (next_mask_cases n) (vstar n) (nextPoint n) (endpoint n)
    (next_endpoint_pos n) (next_bottleneck_pos n) (next_endpoint_eq n) (next_slack n)
    (maskSign activeMask) (winner_affine n) (next_affine n) (next_gap_positive n) (next_other_strict n)
#print axioms next_exact_segment

#print axioms next_mask_cases
#print axioms next_slack
#print axioms next_den_eq
#print axioms next_g_eq
#print axioms next_b_eq
end
end MathProofs.CorrelationGapBlockGridReduction.CertPoly.Stability05
