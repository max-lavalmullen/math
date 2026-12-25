import MathProofs.OrderValueActiveSecondOrder.FourthOrderGlobalTransfer
import MathProofs.OrderValueActiveSecondOrder.FourthOrderScalarSlack
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 0
/-- Unnormalized finite gap envelope and the three nonnegative losses
of the fourth-order estimate. -/
def FourthGlobalProfile.gapEnvelope (W:FourthGlobalProfile):ℝ:=
  let A:=1+W.L W.k-W.err W.k W.n
  (W.m:ℝ)-A^2/(2*W.p)+A/2+W.Moment

def FourthGlobalProfile.revEnvelope (W:FourthGlobalProfile):ℝ:=
  ((W.m:ℝ)+1)*((W.m:ℝ)+2)*(5/2+(5/2)*W.Y)+
  (W.m:ℝ)*((W.m:ℝ)+1)*W.p/2-(W.m:ℝ)*W.τ

def FourthGlobalProfile.gapSlack (W:FourthGlobalProfile):ℝ:=
  W.gapEnvelope-(∑ j∈range W.m,W.g (j+1))

def FourthGlobalProfile.revSlack (W:FourthGlobalProfile):ℝ:=
  (((W.m:ℝ)+1)*((W.m:ℝ)+2)*W.R-W.revEnvelope)/(W.m:ℝ)

def FourthGlobalProfile.priceSlack (W:FourthGlobalProfile):ℝ:=
  (∑ j∈range W.m,W.g (j+1))-W.price*((W.m:ℝ)+1)*((W.m:ℝ)+2)*W.R/(W.m:ℝ)

theorem fourth_profile_family_slacks (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0))
    (Cap:Tendsto (fun i=>(Q i).Mbar) atTop (𝓝 (1/b)))
    (T:Tendsto (fun i=>(Q i).Tbar) atTop (𝓝 b))
    (Tau:Tendsto (fun i=>(Q i).τ) atTop (𝓝 0))
    (sharp:Tendsto (fun i=>(2/5-(Q i).price-(2*b/5)*(Q i).u^2-(4/(5*α))*(Q i).u^3)/(Q i).u^4) atTop (𝓝 (-12/25))):
    Tendsto (fun i=>(Q i).gapSlack) atTop (𝓝 0) ∧
    Tendsto (fun i=>(Q i).revSlack) atTop (𝓝 0) ∧
    Tendsto (fun i=>(Q i).priceSlack) atTop (𝓝 0):=by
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
  let num i:=1-v i*u i^2/2-u i^3/h i+g4 i*u i^4
  let den i:=5/2+u i^2/(2*v i)+5/2*h i/v i*u i^3+d4 i*u i^4
  have Bound:∀ᶠ i in atTop,(Q i).price≤num i/den i ∧
    0≤(Q i).gapSlack ∧ 0≤(Q i).revSlack ∧ 0≤(Q i).priceSlack ∧
    (Q i).gapSlack+(Q i).priceSlack+(Q i).price*(Q i).revSlack=(num i-(Q i).price*den i)/(u i)^4:=by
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
    have priceB:W.price≤num i/den i:=(le_div_iff₀ Di).mpr ((mul_le_mul_of_nonneg_left Dlow price0).trans (priceN.trans GG))
    have gs:0≤W.gapSlack:=sub_nonneg.mpr Gap
    have rs:0≤W.revSlack:=by
      unfold FourthGlobalProfile.revSlack FourthGlobalProfile.revEnvelope FourthGlobalProfile.τ
      exact div_nonneg (sub_nonneg.mpr Rev) mR.le
    have ps:0≤W.priceSlack:=by
      have J:W.price*(N*W.R)≤(W.m:ℝ)*(∑ j∈range W.m,W.g (j+1)):=(le_div_iff₀ (mul_pos Np Rp)).mp priceU
      unfold FourthGlobalProfile.priceSlack
      apply sub_nonneg.mpr
      apply (div_le_iff₀ mR).mpr
      dsimp [N] at J
      nlinarith only [J]
    have GE:W.u^4*W.gapEnvelope=num i:=gI
    have DE:W.revEnvelope/(W.m:ℝ)^2=den i:=by
      unfold FourthGlobalProfile.revEnvelope
      change _=5/2+W.u^2/(2*W.v)+5/2*W.h/W.v*W.u^3+fourthGlobalD4 W.u W.v W.h W.τ*W.u^4
      rw [←dI,Me,pE,YE]
      field_simp [ui.ne'];ring
    have Mu:W.u^4*(W.m:ℝ)=1:=by rw [Me];field_simp [ui.ne']
    have E:W.gapSlack+W.priceSlack+W.price*W.revSlack=(num i-W.price*den i)/(u i)^4:=by
      rw [←GE,←DE]
      unfold FourthGlobalProfile.gapSlack FourthGlobalProfile.priceSlack FourthGlobalProfile.revSlack
      change _=(_-_)/W.u^4
      have M0:(W.m:ℝ)=1/W.u^4:=Me
      rw [M0]
      field_simp [ui.ne'];ring
    exact ⟨priceB,gs,rs,ps,E⟩
  obtain ⟨Z,priceT⟩:=fourth_scalar_price_slack u v h g4 d4 (fun i=>(Q i).price) b α bp ap b2 a2 U V H G D up (Bound.mono fun _ J=>J.1) sharp
  have pricePos:∀ᶠ i in atTop,1/5<(Q i).price:=priceT.eventually_const_lt (by norm_num)
  have gs:Tendsto (fun i=>(Q i).gapSlack) atTop (𝓝 0):=by
    apply squeeze_zero' (Bound.mono fun _ J=>J.2.1) _ Z
    filter_upwards [Bound,pricePos] with i J P
    linarith only [J.2.2.2.1,J.2.2.2.2,mul_nonneg (by linarith : 0≤(Q i).price) J.2.2.1]
  have ps:Tendsto (fun i=>(Q i).priceSlack) atTop (𝓝 0):=by
    apply squeeze_zero' (Bound.mono fun _ J=>J.2.2.2.1) _ Z
    filter_upwards [Bound,pricePos] with i J P
    linarith only [J.2.1,J.2.2.2.2,mul_nonneg (by linarith : 0≤(Q i).price) J.2.2.1]
  have rs:Tendsto (fun i=>(Q i).revSlack) atTop (𝓝 0):=by
    apply squeeze_zero' (Bound.mono fun _ J=>J.2.2.1) _ (show Tendsto (fun i=>5*((num i-(Q i).price*den i)/(u i)^4)) atTop (𝓝 0) by simpa using (tendsto_const_nhds (x:=(5:ℝ))).mul Z)
    filter_upwards [Bound,pricePos] with i J P
    have K:=mul_nonneg (show 0≤(Q i).price-1/5 by linarith) J.2.2.1
    nlinarith only [J.2.1,J.2.2.2.1,J.2.2.2.2,K]
  exact ⟨gs,rs,ps⟩

#print axioms fourth_profile_family_slacks
end
end HeterogeneousSure
end OrderValue
