import MathProofs.OrderValueActiveSecondOrder.FourthOrderGlobalFamily
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem fourth_profile_scale (S:FourthGlobalProfile)(mp:0<S.m)(pp:0<S.p):
    (S.m:ℝ)=1/S.u^4 ∧ S.p=S.u^2/S.v ∧ S.Y=S.h*S.u^3/S.v:=by
  have up:0<S.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos S.m mp;positivity
  have M:(S.m:ℝ)=1/S.u^4:=by unfold FourthGlobalProfile.u fourthU;rw [inv_pow,one_div,inv_inv,fourthW_pow]
  have Pbar:0<S.pbar:=div_pos pp (sq_pos_of_pos up)
  have Vp:0<S.v:=one_div_pos.mpr Pbar
  refine ⟨M,?_,?_⟩
  · unfold FourthGlobalProfile.v FourthGlobalProfile.pbar;field_simp [up.ne',pp.ne'] <;> ring
  · unfold FourthGlobalProfile.h FourthGlobalProfile.v FourthGlobalProfile.pbar FourthGlobalProfile.Ybar
    field_simp [up.ne',pp.ne'] <;> ring

theorem fourth_profile_s_scaled (S:FourthGlobalProfile)(mp:0<S.m)(pp:0<S.p)(Yp:0<S.Y)(Pp:0<S.P):
    S.s=fourthGlobalSScaled S.u S.v S.h S.Pbar S.Δ S.e S.tail:=by
  have up:0<S.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos S.m mp;positivity
  have pbarp:0<S.pbar:=div_pos pp (sq_pos_of_pos up)
  have vp:0<S.v:=one_div_pos.mpr pbarp
  have hp:0<S.h:=div_pos (by unfold FourthGlobalProfile.Ybar;positivity) pbarp
  have Pbarp:0<S.Pbar:=div_pos Pp (sq_pos_of_pos up)
  obtain ⟨M,pE,YE⟩:=fourth_profile_scale S mp pp
  have diff:S.Pbar-1/S.v=S.Δ*S.u:=by
    unfold FourthGlobalProfile.Δ FourthGlobalProfile.v
    simp only [one_div,inv_inv,div_mul_cancel₀ _ up.ne']
  have PE:S.P=S.Pbar*S.u^2:=by unfold FourthGlobalProfile.Pbar;field_simp [up.ne']
  have E:S.err S.k S.n=S.e*S.p:=by unfold FourthGlobalProfile.e;field_simp [pp.ne']
  have T:(1-S.ρ)^S.k=S.tail*S.u:=by unfold FourthGlobalProfile.tail;field_simp [up.ne']
  have L:=fourth_global_s_identity S.u S.v S.h S.Pbar S.Δ S.e S.tail up vp hp Pbarp diff
  dsimp only at L
  rw [←pE,←YE,←PE,←E,←T] at L
  exact L

theorem fourth_profile_moment_scaled (S:FourthGlobalProfile)(mp:0<S.m)(Yp:0<S.Y)(Pp:0<S.P):
    S.Moment=S.Pbar*(1-S.ρ)^2/(S.ρ/S.u)^2:=by
  have up:0<S.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos S.m mp;positivity
  have ρp:0<S.ρ:=div_pos Yp Pp
  unfold FourthGlobalProfile.Moment FourthGlobalProfile.Pbar
  change S.P*(1-S.ρ)^2/S.ρ^2=S.P/S.u^2*(1-S.ρ)^2/(S.ρ/S.u)^2
  field_simp [up.ne',ρp.ne'] <;> ring

theorem fourth_profile_A_exact (S:FourthGlobalProfile)(mp:0<S.m)(pp:0<S.p)(Yp:0<S.Y):
    1+S.L S.k-S.err S.k S.n=1+S.u/(S.v*S.h)+S.u^2/S.v*(S.s-1):=by
  have up:0<S.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos S.m mp;positivity
  obtain ⟨_,pE,YE⟩:=fourth_profile_scale S mp pp
  have vp:0<S.v:=one_div_pos.mpr (div_pos pp (sq_pos_of_pos up))
  have pbarp:0<S.pbar:=div_pos pp (sq_pos_of_pos up)
  have hp:0<S.h:=div_pos (by unfold FourthGlobalProfile.Ybar;positivity) pbarp
  have E:S.L S.k-S.err S.k S.n = S.p^2/S.Y-S.p+S.s*S.p:=by unfold FourthGlobalProfile.s;field_simp [pp.ne'];ring
  rw [show 1+S.L S.k-S.err S.k S.n=1+(S.L S.k-S.err S.k S.n) by ring,E,pE,YE]
  field_simp [up.ne',vp.ne',hp.ne'] <;> ring

theorem fourth_family_s_and_moment (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(a2:α^2=b)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0))
    (Cap:Tendsto (fun i=>(Q i).Mbar) atTop (𝓝 (1/b)))
    (T:Tendsto (fun i=>(Q i).Tbar) atTop (𝓝 b)):
    Tendsto (fun i=>(Q i).s) atTop (𝓝 0) ∧ Tendsto (fun i=>(Q i).Moment) atTop (𝓝 (1/(b*α^2))) :=by
  have U:Tendsto (fun i=>(Q i).u) atTop (𝓝 0):=fourthU_limit.comp M
  obtain ⟨V,H,PB,Δ,ρ⟩:=fourth_family_normalized_limits Q b α bp ap a2 M valid P Y B
  have E:=fourth_family_error_limit Q b α bp ap M valid P PB Y B Cap T
  have tail:Tendsto (fun i=>(Q i).tail) atTop (𝓝 0):=by
    apply fourth_window_tail_limit (fun i=>(Q i).m) (fun i=>(Q i).ρ) α ap M ρ
    filter_upwards [valid] with i hi
    obtain ⟨_,_,_,_,_,_,_,_,_,Yp,_,_,Pp,YP,_⟩:=hi
    exact ⟨div_pos Yp Pp,(div_le_one Pp).mpr YP⟩
  have S:=fourthGlobalSScaled_limit (fun i=>(Q i).u) (fun i=>(Q i).v) (fun i=>(Q i).h) (fun i=>(Q i).Pbar)
    (fun i=>(Q i).Δ) (fun i=>(Q i).e) (fun i=>(Q i).tail) b α bp ap U V H PB Δ E tail
  have ρ0:Tendsto (fun i=>(Q i).ρ) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>(Q i).ρ/(Q i).u*(Q i).u) atTop (𝓝 0) by simpa using ρ.mul U).congr'
    filter_upwards [M.eventually_gt_atTop 0] with i mi
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mi;positivity
    field_simp [up.ne']
  refine ⟨?_,?_⟩
  · apply S.congr'
    filter_upwards [valid] with i hi
    obtain ⟨mp,_,_,_,_,_,_,_,pp,Yp,_,_,Pp,_⟩:=hi
    exact (fourth_profile_s_scaled (Q i) mp pp Yp Pp).symm
  · have L:= (PB.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub ρ0 |>.pow 2)).div (ρ.pow 2) (by positivity)
    have E:(1/b*(1-0)^2)/α^2=1/(b*α^2):=by ring
    rw [E] at L
    apply L.congr'
    filter_upwards [valid] with i hi
    obtain ⟨mp,_,_,_,_,_,_,_,_,Yp,_,_,Pp,_⟩:=hi
    exact (fourth_profile_moment_scaled (Q i) mp Yp Pp).symm

/-- All the normalized finite bounds together imply the unrestricted
fourth-order lower bound for any family whose first-order rank
parameters converge to their third-order-rigid leading constants. -/
theorem fourth_profile_family_lower (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0))
    (Cap:Tendsto (fun i=>(Q i).Mbar) atTop (𝓝 (1/b)))
    (T:Tendsto (fun i=>(Q i).Tbar) atTop (𝓝 b))
    (Tau:Tendsto (fun i=>(Q i).τ) atTop (𝓝 0))
    (ε:ℝ)(ep:0<ε):
    ∀ᶠ i in atTop,-12/25-ε<
      (2/5-(Q i).price-(2*b/5)*(Q i).u^2-(4/(5*α))*(Q i).u^3)/(Q i).u^4:=by
  let u:=fun i=>(Q i).u
  let v:=fun i=>(Q i).v
  let h:=fun i=>(Q i).h
  let s:=fun i=>(Q i).s
  let g4:=fun i=>fourthGlobalG4 (u i) (v i) (h i) (s i) (Q i).Moment
  let d4:=fun i=>fourthGlobalD4 (u i) (v i) (h i) (Q i).τ
  have U:Tendsto u atTop (𝓝 0):=fourthU_limit.comp M
  obtain ⟨V,H,PB,Δ,ρ⟩:=fourth_family_normalized_limits Q b α bp ap a2 M valid P Y B
  obtain ⟨S,Mo⟩:=fourth_family_s_and_moment Q b α bp ap a2 M valid P Y B Cap T
  have G:=fourthGlobalG4_limit u v h s (fun i=>(Q i).Moment) b α bp ap U V H S Mo
  have D:=fourthGlobalD4_limit u v h (fun i=>(Q i).τ) b α bp U V H Tau
  have up:∀ᶠ i in atTop,0<u i:=M.eventually_gt_atTop 0 |>.mono (fun i hi=>by dsimp [u,FourthGlobalProfile.u,fourthU];have:=fourthW_pos (Q i).m hi;positivity)
  have win:=fourth_window_eventual (fun i=>(Q i).m) (fun i=>(Q i).t) b bp M T
  have Alim:Tendsto (fun i=>1+u i/(v i*h i)+u i^2/v i*(s i-1)) atTop (𝓝 1):=by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add (U.div (V.mul H) (by positivity))).add
      (((U.pow 2).div V bp.ne').mul (S.sub (tendsto_const_nhds (x:=(1:ℝ))))))
  have Den:Tendsto (fun i=>5/2+u i^2/(2*v i)+5/2*h i/v i*u i^3+d4 i*u i^4) atTop (𝓝 (5/2:ℝ)):=by
    have A:ContinuousAt (fun x:ℝ×ℝ×ℝ×ℝ=>5/2+x.1^2/(2*x.2.1)+5/2*x.2.2.1/x.2.1*x.1^3+x.2.2.2*x.1^4) (0,b,α,15/2):=by
      fun_prop (disch:=norm_num [bp.ne'])
    simpa [Function.comp_def] using A.tendsto.comp (U.prodMk_nhds (V.prodMk_nhds (H.prodMk_nhds D)))
  have Bound:∀ᶠ i in atTop,(Q i).price≤
      (1-v i*u i^2/2-u i^3/h i+g4 i*u i^4)/(5/2+u i^2/(2*v i)+5/2*h i/v i*u i^3+d4 i*u i^4):=by
    filter_upwards [valid,win,Alim.eventually_const_lt (show (0:ℝ)<1 by norm_num),Den.eventually_const_lt (show (0:ℝ)<5/2 by norm_num),V.eventually_const_lt bp,H.eventually_const_lt ap,up] with i hi wi Ai Di vi hp ui
    let W:=Q i
    have mp:0<W.m:=wi.1
    have ppos:0<W.p:=hi.2.2.2.2.2.2.2.2.1
    have ypos:0<W.Y:=hi.2.2.2.2.2.2.2.2.2.1
    have ⟨Me,pE,YE⟩:=fourth_profile_scale W mp ppos
    have AE:=fourth_profile_A_exact W mp ppos ypos
    have A0:0≤1+W.L W.k-W.err W.k W.n:=by rw [AE];exact Ai.le
    have kt:W.k≤W.t:=wi.2.2.1.le
    have km:W.k<W.m:=wi.2.2.2.2
    have np:0<W.n:=wi.2.2.2.1
    have nt:2*W.n≤W.t:=by unfold FourthGlobalProfile.n;omega
    have Gap:=fourth_profile_gap_bound W hi W.k W.n kt km np nt A0
    dsimp only at Gap
    have Rev:=fourth_profile_rev_bound W hi
    have gI:=fourth_global_gap_identity W.u W.v W.h W.s W.Moment ui vi hp
    dsimp only at gI
    rw [←AE,←Me,←pE] at gI
    have GG:W.u^4*(∑ j∈range W.m,W.g (j+1))≤1-W.v*W.u^2/2-W.u^3/W.h+g4 i*W.u^4:=by
      exact (mul_le_mul_of_nonneg_left Gap (pow_nonneg ui.le _)).trans_eq gI
    have dI:=fourth_global_den_identity W.u W.v W.h W.τ ui vi
    dsimp only at dI
    -- use exact normalized scales in the denominator
    have Dlow:5/2+W.u^2/(2*W.v)+5/2*W.h/W.v*W.u^3+d4 i*W.u^4≤
        ((W.m:ℝ)+1)*((W.m:ℝ)+2)*W.R/((W.m:ℝ)^2):=by
      rw [←dI,←Me]
      have mR:0<(W.m:ℝ):=by exact_mod_cast mp
      have Y1:W.h*W.u^3/W.v=W.Y:=YE.symm
      rw [show 5/2*W.h*W.u^3/W.v=5/2*W.Y by rw [←Y1];ring,←pE]
      have J:=div_le_div_of_nonneg_right Rev (sq_nonneg (W.m:ℝ))
      have K:(((W.m:ℝ)+1)*((W.m:ℝ)+2)*(5/2+5/2*W.Y)+(W.m:ℝ)*((W.m:ℝ)+1)*W.p/2-(W.m:ℝ)*(W.p*W.t-1))/((W.m:ℝ)^2)=
          ((W.m:ℝ)+1)*((W.m:ℝ)+2)/(W.m:ℝ)^2*(5/2+5/2*W.Y)+W.p*((W.m:ℝ)+1)/(2*(W.m:ℝ))-W.τ/(W.m:ℝ):=by
        unfold FourthGlobalProfile.τ
        field_simp [mR.ne'] <;> ring
      rw [K] at J
      exact J
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,Rp,_,price0,priceU⟩:=hi
    let N:ℝ:=((W.m:ℝ)+1)*((W.m:ℝ)+2)
    have Np:0<N:=by dsimp [N];positivity
    have mR:0<(W.m:ℝ):=by exact_mod_cast mp
    have priceN:W.price*(N*W.R/(W.m:ℝ)^2)≤W.u^4*(∑ j∈range W.m,W.g (j+1)):=by
      have J:W.price*(N*W.R)≤(W.m:ℝ)*(∑ j∈range W.m,W.g (j+1)):=(le_div_iff₀ (mul_pos Np Rp)).mp priceU
      have K:=div_le_div_of_nonneg_right J (sq_nonneg (W.m:ℝ))
      have I:W.u^4=1/(W.m:ℝ):=by rw [Me,one_div_div,div_one]
      rw [I]
      convert K using 1 <;> field_simp [mR.ne'] <;> ring
    apply (le_div_iff₀ Di).mpr
    exact (mul_le_mul_of_nonneg_left Dlow price0).trans (priceN.trans GG)
  exact fourth_global_scalar_eventual u v h g4 d4 (fun i=>(Q i).price) b α bp ap b2 a2 U V H G D up Bound ε ep

#print axioms fourth_profile_scale
#print axioms fourth_profile_s_scaled
#print axioms fourth_profile_moment_scaled
#print axioms fourth_profile_A_exact
#print axioms fourth_family_s_and_moment
#print axioms fourth_profile_family_lower
end
end HeterogeneousSure
end OrderValue
