import MathProofs.OrderValueActiveSecondOrder.FourthOrderActualRigidityProfile
import MathProofs.OrderValueActiveSecondOrder.FourthOrderGlobalTransfer
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
theorem actual_integrable_fourth_slacks_data {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω  →  ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0  ≤  X w)
    {n:ℕ}(c:Fin n  →  NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x  →  (c i:ℝ)  ≤  (c b:ℝ)):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let S:=activeSet F B c U
    let m:ℝ:=S.card
    let G:=oneRandomStages F c x
    ∀ z β δ K lam:ℝ,0<z   →   z^2=m   →   0<β   →   β^2=2/5   →   0<K   →   δ  ≤  K   →   K<z/5   →  
      0<lam   →   lam  ≤  2/5-K/z   →  
      δ*((5/2)*((m+1)*(m+2))/m^2+90*K/z)-β  ≤  lam*z/4   →  
      z*(2/5-m*(1-hiddenOrder G/revealedOrder G))  ≤  δ   →  
      S.Nonempty   →   0<revealedOrder G   → 0≤m*(1-hiddenOrder G/revealedOrder G) →  
      let d:=xAvg F B c S
      let baseline:=max 0 (F (F 0)-B)
      ∃ Q:ExactThirdOrderData S.card z β δ K lam,
        0<d ∧ Q.q=(base F B-5/2*d)/d ∧ Q.baseline=baseline/d ∧
        Q.Y=average (fun i=>max 0 (surplus F B (c i)-baseline)) S/d ∧
        5/2*Q.Y+3/2*Q.baseline+stageDefect F d/(4*d) ≤ Q.q ∧
        (0<Q.Y → ∃ A:FourthGlobalProfile,A.valid ∧ A.m=S.card ∧ A.t=Q.t ∧ A.p=Q.p ∧ A.Y=Q.Y ∧
         A.baseline=Q.baseline ∧ A.cap=Q.pfull ∧ A.price=m*(1-hiddenOrder G/revealedOrder G) ∧
         A.p=subsetAvg S A.t (fun T=>F (top c T)-B)/d ∧
         A.cap=subsetAvg S S.card (fun T=>F (top c T)-B)/d ∧
         A.R=revealedOrder G/d ∧
         (∑ j∈range S.card,A.V (j+1))=(m+1)*(m+2)*(revealedOrder G-base F B)/d ∧
         (∑ j∈range S.card,A.g (j+1))=(m+1)*(m+2)*(revealedOrder G-hidSet G (insert b (insert x S)))/d):=by
  dsimp only
  intro z β δ K lam hz hz2 bp hβ hK δK large lp lL small hδ hne Rpos price0
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let B:ℝ:=c b
  let S:=activeSet F B c U
  let G:=oneRandomStages F c x
  have shape:=integrable_stage_shape P X hx ix px
  have xu:x∉U:=by simp [U]
  have bu:b∉U:=by simp [U]
  have ub:∀ i∈U,(c i:ℝ)  ≤  B:=by intro i hi;exact bounds i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  let M:=actualRecurrences F shape c x b bx U xu bu ub
  have allU:insert b (insert x U)=(Finset.univ:Finset (Fin n)):=by ext i;simp [U];tauto
  have Rval:M.RB U=revealedOrder G:=by
    change revTest G id (insert b (insert x U))=revealedOrder G
    rw [allU];simp [revealedOrder,revTest]
  have Hval:M.HB U=hiddenOrder G:=by
    change hidSet G (insert b (insert x U))=hiddenOrder G
    rw [allU];simp [hiddenOrder,hidSet]
  have RP:0<M.RB U:=Rval ▸ Rpos
  change z*(2/5-(S.card:ℝ)*(1-hiddenOrder G/revealedOrder G))  ≤  δ at hδ
  rw [←Rval,←Hval] at hδ
  rcases le_or_gt B (F 0) with h|h
  · have E:=high_mean_full_eq M shape h ub U Subset.rfl
    rw [←E,div_self RP.ne',sub_self,mul_zero,sub_zero] at hδ
    exfalso
    linarith only [hδ,large,δK,hz]
  · have Ss:S⊆U:=active_subset U
    have Re:=rb_eq_prune M shape U Subset.rfl
    have He:=hb_ge_prune M shape ub U Subset.rfl
    change M.RB U=M.RB S at Re
    change M.HB S  ≤  M.HB U at He
    have RPS:0<M.RB S:=Re ▸ RP
    have AP:∀ i∈S,B  ≤  F (c i):=fun i hi=>(active_mem U i).mp hi |>.2
    let Q:Recurrences F c B S := ⟨M.H,M.R,M.HB,M.RB,
      fun T hs=>M.h_rec T (hs.trans Ss),fun T hs=>M.r_rec T (hs.trans Ss),
      fun T hs=>M.hb_rec T (hs.trans Ss),fun T hs=>M.rb_rec T (hs.trans Ss)⟩
    have I:=div_le_div_of_nonneg_right He RPS.le
    have J:=mul_le_mul_of_nonneg_left (sub_le_sub_left I 1) (show 0  ≤  (S.card:ℝ) from Nat.cast_nonneg _)
    have H:=mul_le_mul_of_nonneg_left (sub_le_sub_left J (2/5)) hz.le
    rw [Re] at hδ
    have δQ:z*(2/5-(S.card:ℝ)*(1-Q.HB S/Q.RB S))  ≤  δ:=H.trans hδ
    obtain ⟨T,dp,qe,be,Ye,budget,pe,pf,cross⟩:=active_exact_fourth_order_linked Q shape h.le (fun i hi=>ub i (Ss hi)) hne AP
      (integralStage_lipschitz P X ix) RPS z β δ K lam hz hz2 bp hβ hK δK large lp lL small δQ
    refine ⟨T,dp,qe,be,Ye,budget,?_⟩
    intro Yp
    have Qbudget:5/2*T.Y≤T.q:=by
      have bn:=T.basen
      have Dn:0≤stageDefect F (xAvg F B c S):=by unfold stageDefect;linarith only [shape.upper _ dp.le]
      linarith only [budget,mul_nonneg (by norm_num:0≤(3/2:ℝ)) bn,
        div_nonneg Dn (mul_nonneg (by norm_num) dp.le : 0≤4*xAvg F B c S)]
    have PU:(S.card:ℝ)*(1-hiddenOrder G/revealedOrder G)≤(S.card:ℝ)*(1-Q.HB S/Q.RB S):=by
      rw [←Rval,←Hval,Re]
      exact J
    obtain ⟨A,valid,am,att,ap,aY,ab,ac,apr,aR,ai,aV,aG⟩:=active_fourth_linked_profile Q shape h.le (fun i hi=>ub i (Ss hi)) hne AP RPS z β δ K lam T dp qe be Ye Qbudget pe pf cross Yp _ price0 PU
    refine ⟨A,valid,am,att,ap,aY,ab,ac,apr,by rw [ap,att];exact pe,by rw [ac];exact pf,?_,?_,?_⟩
    · rw [←Rval,Re];exact aR
    · rw [←Rval,Re];exact aV
    · rw [←Rval,Re];exact aG

#print axioms actual_integrable_fourth_slacks_data
end
end HeterogeneousSure
end OrderValue
