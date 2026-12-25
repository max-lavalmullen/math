import MathProofs.OrderValueActiveSecondOrder.FourthOrderGlobalFamily
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- Actual normalized rank data, with all scalar quantities identified
with the third-order certificate used for the sharp-family limits. -/
theorem active_fourth_minimal_profile (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (bounds:∀ i∈U,(c i:ℝ)≤B)(hne:U.Nonempty)(active:∀ i∈U,B≤F (c i))
    (Rpos:0<M.RB U)(z b δ K lam:ℝ)(T:ExactThirdOrderData U.card z b δ K lam)
    (dpos:0<xAvg F B c U)
    (qeq:T.q=(base F B-5/2*xAvg F B c U)/xAvg F B c U)
    (beq:T.baseline=max 0 (F (F 0)-B)/xAvg F B c U)
    (Yeq:T.Y=average (fun i=>max 0 (surplus F B (c i)-max 0 (F (F 0)-B))) U/xAvg F B c U)
    (budget:5/2*T.Y≤T.q)
    (peq:T.p=subsetAvg U T.t (fun S=>F (top c S)-B)/xAvg F B c U)
    (pfull:T.pfull=subsetAvg U U.card (fun S=>F (top c S)-B)/xAvg F B c U)
    (cross:xAvg F B c U≤subsetAvg U T.t (subsetV M))
    (pre:∀ r:ℕ,1≤r → r<T.t → subsetAvg U r (subsetV M)<xAvg F B c U)
    (Yp:0<T.Y)(price:ℝ)(price0:0≤price)
    (priceU:price≤(U.card:ℝ)*(1-M.HB U/M.RB U)):
    ∃ Q:FourthGlobalProfile,Q.valid ∧ Q.m=U.card ∧ Q.t=T.t ∧ Q.p=T.p ∧ Q.Y=T.Y ∧
      Q.baseline=T.baseline ∧ Q.cap=T.pfull ∧ Q.price=price ∧
      Q.R=M.RB U/xAvg F B c U ∧
      (∀ j:ℕ,Q.inc j=subsetAvg U (min (j+1) U.card) (fun S=>F (top c S)-B)/xAvg F B c U) ∧
      (∑ j∈range U.card,Q.V (j+1))=(((U.card:ℝ)+1)*((U.card:ℝ)+2))*(M.RB U-base F B)/xAvg F B c U ∧
      (∑ j∈range U.card,Q.g (j+1))=(((U.card:ℝ)+1)*((U.card:ℝ)+2))*(M.RB U-M.HB U)/xAvg F B c U ∧
      (∀ r:ℕ,1≤r → r<Q.t → Q.V r<1):=by
  let d:=xAvg F B c U
  let a(j:ℕ):ℝ:=subsetAvg U (min (j+1) U.card) (fun S=>F (top c S)-B)/d
  let v(r:ℕ):ℝ:=subsetAvg U r (subsetV M)/d
  let g(r:ℕ):ℝ:=subsetAvg U r (subsetG M)/d
  let y(i:α):NNReal:=Real.toNNReal ((F (c i)-B)/d)
  let b0:NNReal:=Real.toNNReal T.baseline
  let Z(i:α):NNReal:=y i-b0
  let P:=subsetAvg U T.t (top Z)
  have dp:0<d:=dpos
  have mp:0<U.card:=card_pos.mpr hne
  have b0eq:(b0:ℝ)=T.baseline:=by change max T.baseline 0=T.baseline; exact max_eq_left T.basen
  have YZ:average (fun i=>(Z i:ℝ)) U=T.Y:=by
    rw [Yeq]
    unfold average
    rw [div_div]
    have H:(∑ i∈U,(Z i:ℝ))=(∑ i∈U,max 0 (surplus F B (c i)-max 0 (F (F 0)-B)))/d:=by
      rw [sum_div]
      apply sum_congr rfl
      intro i hi
      have yp:0≤(F (c i)-B)/d:=div_nonneg (sub_nonneg.mpr (active i hi)) dp.le
      change ((y i-b0:NNReal):ℝ)=_
      rw [NNReal.coe_sub_def,b0eq,beq]
      change max ((y i:ℝ)-max 0 (F (F 0)-B)/d) 0=_
      have E:(y i:ℝ)=(F (c i)-B)/d:=by change max ((F (c i)-B)/d) 0=(F (c i)-B)/d; exact max_eq_left yp
      rw [E,←sub_div,max_comm,←max_div_div_right dp.le,zero_div];rfl
    rw [H]
    ring
  have monoA:Monotone a:=by
    intro i j ij
    have H:∀ r s:ℕ,r≤s→s≤U.card→
        subsetAvg U r (fun S=>F (top c S)-B)≤subsetAvg U s (fun S=>F (top c S)-B):=by
      intro r s rs
      induction s,rs using Nat.le_induction with
      | base=>intro _;rfl
      | succ s rs ih=>intro sm;exact (ih (by omega)).trans (subsetAvg_mono_rank U s sm _ (fun S W h=>sub_le_sub_right (hF.mono (top_mono c h)) B))
    exact div_le_div_of_nonneg_right (H _ _ (min_le_min_right _ (by omega)) (min_le_right _ _)) dp.le
  have veq:∀ r≤U.card,v r=∑ j∈range r,a j:=by
    intro r rm
    dsimp [v,a]
    rw [averaged_V_sum M hF muB active r rm,sum_div]
    apply sum_congr rfl
    intro j hj
    rw [min_eq_left (by have J:=mem_range.mp hj;omega)]
  have gc:∀ r:ℕ,1≤r → r≤U.card → g r≤1 ∧ g r≤v r:=by
    intro r rp rm
    exact ⟨(div_le_one dp).mpr (averaged_G_le_x M hF muB active r (by omega) rm),
      div_le_div_of_nonneg_right (averaged_G_le_V M r) dp.le⟩
  have pcross:T.p=a (T.t-1):=by dsimp [a];rw [show T.t-1+1=T.t by have:=T.tpos;omega,min_eq_left T.tmax];exact peq
  have topT:subsetAvg U T.t (top y)=T.p:=by rw [normalized_rank_surplus hF dp active T.t T.tpos T.tmax];exact peq.symm
  have topFull:subsetAvg U U.card (top y)=T.pfull:=by rw [normalized_rank_surplus hF dp active U.card mp le_rfl];exact pfull.symm
  have Ppos:0<P:=by
    have H:∀ r s:ℕ,r≤s→s≤U.card→subsetAvg U r (top Z)≤subsetAvg U s (top Z):=by
      intro r s rs
      induction s,rs using Nat.le_induction with
      | base=>intro _;rfl
      | succ s rs ih=>intro sm;exact (ih (by omega)).trans (subsetAvg_mono_rank U s sm _ (fun S W h=>top_mono Z h))
    have L:=H 1 T.t T.tpos T.tmax
    rw [top_rank_one_mean,YZ] at L
    exact Yp.trans_le L
  have YP:T.Y≤P:=by
    have H:∀ r s:ℕ,r≤s→s≤U.card→subsetAvg U r (top Z)≤subsetAvg U s (top Z):=by
      intro r s rs
      induction s,rs using Nat.le_induction with
      |base=>intro _;rfl
      |succ s rs ih=>intro sm;exact (ih (by omega)).trans (subsetAvg_mono_rank U s sm _ (fun S W h=>top_mono Z h))
    have L:=H 1 T.t T.tpos T.tmax
    rwa [top_rank_one_mean,YZ] at L
  have Ple:P≤T.p:=by
    rw [←topT]
    apply subsetAvg_mono
    intro S hs
    apply top_le _ (top_nonneg _ _)
    intro i hi
    exact (by exact_mod_cast tsub_le_self : (Z i:ℝ)≤y i).trans (le_top y hi)
  have Pdiff:T.p-P≤T.baseline:=by
    have E:=(averaged_centered_bounds U y b0 T.t T.tmax).2
    rw [b0eq,topT] at E
    linarith only [E]
  have capp:0<T.pfull:=by
    have H:=monoA (show T.t-1≤U.card-1 by have:=T.tmax;omega)
    rw [←pcross] at H
    have E:a (U.card-1)=T.pfull:=by dsimp [a];rw [show U.card-1+1=U.card by omega,min_self];exact pfull.symm
    rw [E] at H
    exact Ppos.trans_le (Ple.trans H)
  have cap:∀ i∈U,(Z i:ℝ)≤T.pfull:=by
    intro i hi
    have L:(Z i:ℝ)≤y i:=by exact_mod_cast (tsub_le_self : Z i≤y i)
    rw [←topFull,subsetAvg_full]
    exact L.trans (le_top y hi)
  have Rank:∀ j n:ℕ,0<j→j<U.card→0<n→2*n≤T.t→
      P*(1-T.Y/P)^j-T.baseline/(1+(T.t:ℝ)*(T.Y/T.pfull))-
        P*((j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2)+(j:ℝ)^2/((U.card:ℝ)-(j:ℝ)))≤T.p-a (j-1):=by
    intro j n jp jm np nt
    have H:=centered_rank_deficit U y b0 T.t j n T.tmax jm nt np Ppos
    dsimp only at H
    rw [YZ,b0eq,topT] at H
    have J:=centered_miss_mean_bound U Z T.t T.tmax hne T.pfull capp cap
    dsimp only at J
    rw [YZ] at J
    have H2:=mul_le_mul_of_nonneg_left J T.basen
    have E:subsetAvg U j (top y)=a (j-1):=by
      rw [normalized_rank_surplus hF dp active j jp jm.le]
      dsimp [a];rw [show j-1+1=j by omega,min_eq_left jm.le]
    rw [E] at H
    linarith only [H,H2,show T.baseline/(1+(T.t:ℝ)*(T.Y/T.pfull))=T.baseline*(1/(1+(T.t:ℝ)*(T.Y/T.pfull))) by ring]
  let R:=M.RB U/d
  have Rp:0<R:=div_pos Rpos dp
  let N:ℝ:=((U.card:ℝ)+1)*((U.card:ℝ)+2)
  have Np:0<N:=by dsimp [N];positivity
  have Rev:=averaged_E_sum M muB U.card le_rfl
  rw [subsetAvg_full] at Rev
  unfold subsetE at Rev
  have VE:(∑ j∈range U.card,v (j+1))=(∑ j∈range U.card,subsetAvg U (j+1) (subsetV M))/d:=by simp [v,sum_div]
  have Rlow:5/2+5/2*T.Y+(∑ j∈range U.card,v (j+1))/N≤R:=by
    rw [VE,←Rev]
    change 5/2+5/2*T.Y+(N*(M.RB U-base F B)/d)/N≤M.RB U/d
    have H:5/2*T.Y≤(base F B-5/2*d)/d:=qeq ▸ budget
    rw [show (N*(M.RB U-base F B)/d)/N=(M.RB U-base F B)/d by field_simp [Np.ne'] <;> ring,sub_div]
    rw [sub_div] at H
    have I:(5/2:ℝ)*d/d=5/2:=mul_div_cancel_right₀ _ dp.ne'
    rw [I] at H
    linarith only [H]
  have D:=averaged_D_sum M hF muB bounds U.card le_rfl
  rw [subsetAvg_full] at D
  unfold subsetD at D
  have GE:(∑ j∈range U.card,g (j+1))=(∑ j∈range U.card,subsetAvg U (j+1) (subsetG M))/d:=by simp [g,sum_div]
  have PU:price≤(U.card:ℝ)*(∑ j∈range U.card,g (j+1))/(N*R):=by
    rw [GE,←D]
    change price≤(U.card:ℝ)*(N*(M.RB U-M.HB U)/d)/(N*(M.RB U/d))
    convert priceU using 1
    field_simp [dp.ne',Np.ne',Rpos.ne'] <;> ring
  let Q:FourthGlobalProfile:=⟨U.card,T.t,a,v,g,T.p,T.Y,T.baseline,T.pfull,P,R,price⟩
  refine ⟨Q,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _=>rfl,?_,?_,?_⟩
  exact ⟨mp,T.tpos,T.tmax,pcross,monoA,veq,gc,(one_le_div dp).mpr cross,Ppos.trans_le Ple,Yp,T.basen,capp,Ppos,YP,Ple,Pdiff,Rank,Rp,Rlow,price0,PU⟩
  · dsimp [Q];rw [VE,←Rev]
  · dsimp [Q];rw [GE,←D]
  · intro r hr ht
    change subsetAvg U r (subsetV M)/d<1
    exact (div_lt_one dp).mpr (pre r hr ht)

#print axioms active_fourth_minimal_profile
end
end HeterogeneousSure
end OrderValue
