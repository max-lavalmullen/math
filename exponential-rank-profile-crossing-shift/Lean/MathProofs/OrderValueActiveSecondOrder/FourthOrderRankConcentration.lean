import MathProofs.OrderValueActiveSecondOrder.FourthOrderProfileAmplification
import MathProofs.OrderValueActiveSecondOrder.FourthOrderThinWindow
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 0

def FourthGlobalProfile.crossResidual (W:FourthGlobalProfile):ℝ:=
  W.DeltaRank W.t-(W.L W.k-W.err W.k W.n)

/-- Fourth-order sharpness forces the full crossing-prefix deficit
and the entire early rank profile, not just the crossing slope. -/
theorem fourth_profile_family_rank_concentration (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(b2:b^2=2/5)(a2:α^2=b)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0))
    (Cap:Tendsto (fun i=>(Q i).Mbar) atTop (𝓝 (1/b)))
    (T:Tendsto (fun i=>(Q i).Tbar) atTop (𝓝 b))
    (Tau:Tendsto (fun i=>(Q i).τ) atTop (𝓝 0))
    (sharp:Tendsto (fun i=>(2/5-(Q i).price-(2*b/5)*(Q i).u^2-(4/(5*α))*(Q i).u^3)/(Q i).u^4) atTop (𝓝 (-12/25))):
    Tendsto (fun i=>(Q i).crossResidual/(Q i).p) atTop (𝓝 0) ∧
    Tendsto (fun i=>(Q i).DeltaRank (Q i).t/(Q i).u) atTop (𝓝 (1/(b*α))) ∧
    (∀ ε:ℝ,0<ε → ∀ᶠ i in atTop,∀ j<(Q i).k,
      |((Q i).p-(Q i).inc j)/(Q i).p-(1-(Q i).ρ)^(j+1)|<ε):=by
  let u:=fun i=>(Q i).u
  let v:=fun i=>(Q i).v
  let h:=fun i=>(Q i).h
  let s:=fun i=>(Q i).s
  have U:Tendsto u atTop (𝓝 0):=fourthU_limit.comp M
  obtain ⟨V,H,PB,Δ,ρ⟩:=fourth_family_normalized_limits Q b α bp ap a2 M valid P Y B
  obtain ⟨S,Mo⟩:=fourth_family_s_and_moment Q b α bp ap a2 M valid P Y B Cap T
  have Err:=fourth_family_error_limit Q b α bp ap M valid P PB Y B Cap T
  obtain ⟨GS,RS,PS⟩:=fourth_profile_family_slacks Q b α bp ap b2 a2 M valid P Y B Cap T Tau sharp
  have win:=fourth_window_eventual (fun i=>(Q i).m) (fun i=>(Q i).t) b bp M T
  have thin:=fourth_window_thin (fun i=>(Q i).m) (fun i=>(Q i).t) b bp M T
  have Alim:Tendsto (fun i=>1+u i/(v i*h i)+u i^2/v i*(s i-1)) atTop (𝓝 1):=by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).add (U.div (V.mul H) (by positivity))).add
      (((U.pow 2).div V bp.ne').mul (S.sub (tendsto_const_nhds (x:=(1:ℝ)))) ))
  have PT:Tendsto (fun i=>(Q i).p*((Q i).t:ℝ)) atTop (𝓝 1):=by
    apply (show Tendsto (fun i=>(Q i).τ+1) atTop (𝓝 1) by simpa using Tau.add (tendsto_const_nhds (x:=(1:ℝ)))).congr
    intro i;unfold FourthGlobalProfile.τ;ring
  have F:∀ᶠ i in atTop,0≤(Q i).crossResidual ∧
      ((Q i).t:ℝ)*(Q i).crossResidual≤128*(Q i).gapSlack ∧
      (∀ j<(Q i).k,|(Q i).p-(Q i).inc j-(Q i).P*(1-(Q i).ρ)^(j+1)|≤(Q i).crossResidual+(Q i).err (Q i).k (Q i).n):=by
    filter_upwards [valid,win,thin,Alim.eventually_const_lt (show (3/4:ℝ)<1 by norm_num),PT.eventually_lt_const (show (1:ℝ)<3/2 by norm_num)] with i hi wi ti AI PI
    let W:=Q i
    have mp:0<W.m:=wi.1
    have pp:0<W.p:=hi.2.2.2.2.2.2.2.2.1
    have yp:0<W.Y:=hi.2.2.2.2.2.2.2.2.2.1
    have tm:W.t≤W.m:=hi.2.2.1
    have up:0<W.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos W.m mp;positivity
    have AE:=fourth_profile_A_exact W mp pp yp
    have A0:0≤1+W.L W.k-W.err W.k W.n:=by rw [AE];exact (by linarith only [AI] :0≤1+u i/(v i*h i)+u i^2/v i*(s i-1))
    have ti1:8*W.k≤W.t:=ti.1
    have ti2:128≤W.t:=ti.2
    have wk:16≤W.k:=wi.2.1
    let r0:=W.t/4
    let r1:=W.t/2
    have kr:W.k<r0:=by dsimp [r0];omega
    have rr:r0≤r1:=by dsimp [r0,r1];omega
    have rt:r1≤W.t:=by dsimp [r1];omega
    have r0R:(r1:ℝ)≤(W.t:ℝ)/2:=by
      have N:2*r1≤W.t:=by dsimp [r1];omega
      have E:(2:ℝ)*(r1:ℝ)≤W.t:=by exact_mod_cast N
      linarith only [E]
    have plat:W.p*(r1:ℝ)≤1+W.L W.k-W.err W.k W.n:=by
      have K:=mul_le_mul_of_nonneg_left r0R pp.le
      rw [AE]
      nlinarith only [K,AI,PI]
    obtain ⟨fk,BA,early⟩:=fourth_profile_gap_amplification W hi r0 r1 kr.le rr rt (by omega) wi.2.2.2.2 wi.2.2.2.1 (by unfold FourthGlobalProfile.n;omega) A0 plat
    let S0:=W.L W.k-W.err W.k W.n
    have C:(W.t-r0:ℕ)≤15*(r0-W.k):=by dsimp [r0];omega
    have CR:((W.t-r0:ℕ):ℝ)≤(16-1)*((r0-W.k:ℕ):ℝ):=by norm_num;exact_mod_cast C
    obtain ⟨D0,DA⟩:=fourth_delta_rank_amplify W hi W.k r0 kr (rr.trans rt) S0 (by linarith only [fk]) 16 (by norm_num) CR
    have U0:0≤W.DeltaRank r0-S0:=by
      have K:=fourth_delta_rank_mono W hi W.k r0 kr.le (rr.trans rt)
      linarith only [K,fk]
    have R:W.t≤8*(r1-r0):=by dsimp [r0,r1];omega
    have RR:(W.t:ℝ)≤8*((r1-r0:ℕ):ℝ):=by exact_mod_cast R
    have K:=mul_le_mul_of_nonneg_left DA (show 0≤(W.t:ℝ) from Nat.cast_nonneg _)
    have J:=mul_le_mul_of_nonneg_right RR U0
    have L: (W.t:ℝ)*(W.DeltaRank W.t-S0)≤128*W.gapSlack:=by nlinarith only [K,J,BA]
    refine ⟨D0,L,?_⟩
    intro j jk
    have I:=early j jk
    have MM:=fourth_delta_rank_mono W hi W.k W.t wi.2.2.1.le le_rfl
    dsimp [FourthGlobalProfile.crossResidual,S0,W] at *
    linarith only [I,MM]
  have C0:Tendsto (fun i=>((Q i).t:ℝ)*(Q i).crossResidual) atTop (𝓝 0):=by
    apply squeeze_zero' (F.mono fun i J=>mul_nonneg (Nat.cast_nonneg _) J.1) (F.mono fun _ J=>J.2.1)
    simpa using GS.const_mul (128:ℝ)
  have C1:Tendsto (fun i=>(Q i).crossResidual/(Q i).p) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>((Q i).t:ℝ)*(Q i).crossResidual/((Q i).p*((Q i).t:ℝ))) atTop (𝓝 0) by simpa using C0.div PT one_ne_zero).congr'
    filter_upwards [valid] with i hi
    have tp:0<((Q i).t:ℝ):=by exact_mod_cast hi.2.1
    have pp:0<(Q i).p:=hi.2.2.2.2.2.2.2.2.1
    change ((Q i).t:ℝ)*(Q i).crossResidual/((Q i).p*((Q i).t:ℝ))=(Q i).crossResidual/(Q i).p
    field_simp [tp.ne',pp.ne'] <;> ring
  have PU:Tendsto (fun i=>(Q i).p/(Q i).u) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>(Q i).pbar*(Q i).u) atTop (𝓝 0) by simpa using P.mul U).congr'
    filter_upwards [M.eventually_gt_atTop 0] with i mi
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mi;positivity
    unfold FourthGlobalProfile.pbar;field_simp [up.ne'];ring
  have C2:Tendsto (fun i=>(Q i).crossResidual/(Q i).u) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>((Q i).crossResidual/(Q i).p)*((Q i).p/(Q i).u)) atTop (𝓝 0) by simpa using C1.mul PU).congr'
    filter_upwards [valid] with i hi
    have pp:0<(Q i).p:=hi.2.2.2.2.2.2.2.2.1
    field_simp [pp.ne'] <;> ring
  have SL:Tendsto (fun i=>((Q i).L (Q i).k-(Q i).err (Q i).k (Q i).n)/(Q i).u) atTop (𝓝 (1/(b*α))) :=by
    have Z:=((tendsto_const_nhds (x:=(1:ℝ))).div (V.mul H) (by positivity)).add ((U.div V bp.ne').mul (S.sub (tendsto_const_nhds (x:=(1:ℝ)))))
    apply (show Tendsto (fun i=>1/(v i*h i)+u i/v i*(s i-1)) atTop (𝓝 (1/(b*α))) by simpa using Z).congr'
    filter_upwards [valid] with i hi
    have mp:0<(Q i).m:=hi.1
    have pp:0<(Q i).p:=hi.2.2.2.2.2.2.2.2.1
    have yp:0<(Q i).Y:=hi.2.2.2.2.2.2.2.2.2.1
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mp;positivity
    have AE:=fourth_profile_A_exact (Q i) mp pp yp
    apply (eq_div_iff up.ne').2
    dsimp [u,v,h,s] at *
    nlinarith only [AE,show (1/((Q i).v*(Q i).h)+(Q i).u/(Q i).v*((Q i).s-1))*(Q i).u=(Q i).u/((Q i).v*(Q i).h)+(Q i).u^2/(Q i).v*((Q i).s-1) by ring]
  have Dlim:Tendsto (fun i=>(Q i).DeltaRank (Q i).t/(Q i).u) atTop (𝓝 (1/(b*α))) :=by
    apply (show Tendsto (fun i=>(Q i).crossResidual/(Q i).u+((Q i).L (Q i).k-(Q i).err (Q i).k (Q i).n)/(Q i).u) atTop (𝓝 (1/(b*α))) by simpa using C2.add SL).congr
    intro i;unfold FourthGlobalProfile.crossResidual;ring
  have RP:Tendsto (fun i=>(Q i).P/(Q i).p) atTop (𝓝 1):=by
    apply (show Tendsto (fun i=>(Q i).Pbar/(Q i).pbar) atTop (𝓝 1) by simpa [bp.ne'] using PB.div P (one_div_ne_zero bp.ne')).congr'
    filter_upwards [M.eventually_gt_atTop 0] with i mi
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mi;positivity
    unfold FourthGlobalProfile.Pbar FourthGlobalProfile.pbar
    rw [div_div_div_comm,div_self (pow_ne_zero _ up.ne'),div_one]
  have ErrT:Tendsto (fun i=>(Q i).crossResidual/(Q i).p+(Q i).e+|(Q i).P/(Q i).p-1|) atTop (𝓝 0) :=by
    simpa using (C1.add Err).add ((RP.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs)
  refine ⟨C1,Dlim,?_⟩
  intro ε ep
  filter_upwards [F,valid,ErrT.eventually_lt_const ep] with i J hi E
  let W:=Q i
  have pp:0<W.p:=hi.2.2.2.2.2.2.2.2.1
  have yp:0<W.Y:=hi.2.2.2.2.2.2.2.2.2.1
  have Pp:0<W.P:=hi.2.2.2.2.2.2.2.2.2.2.2.2.1
  have YP:W.Y≤W.P:=hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ρ0:0≤W.ρ:=div_nonneg yp.le Pp.le
  have ρ1:W.ρ≤1:=(div_le_one Pp).mpr YP
  intro j jk
  have F0:=J.2.2 j jk
  have L:=div_le_div_of_nonneg_right F0 pp.le
  have E1:((W.p-W.inc j)/W.p-W.P/W.p*(1-W.ρ)^(j+1))=(W.p-W.inc j-W.P*(1-W.ρ)^(j+1))/W.p:=by ring
  have L1:|((W.p-W.inc j)/W.p-W.P/W.p*(1-W.ρ)^(j+1))|≤W.crossResidual/W.p+W.err W.k W.n/W.p:=by
    rw [E1,abs_div,abs_of_pos pp,←add_div]
    exact L
  have F1:|(W.P/W.p-1)*(1-W.ρ)^(j+1)|≤|W.P/W.p-1|:=by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ρ1) _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (sub_nonneg.mpr ρ1) (by linarith only [ρ0]))
  have K:=abs_add_le ((W.p-W.inc j)/W.p-W.P/W.p*(1-W.ρ)^(j+1)) ((W.P/W.p-1)*(1-W.ρ)^(j+1))
  have I:(W.p-W.inc j)/W.p-(1-W.ρ)^(j+1)=((W.p-W.inc j)/W.p-W.P/W.p*(1-W.ρ)^(j+1))+((W.P/W.p-1)*(1-W.ρ)^(j+1)):=by ring
  change |(W.p-W.inc j)/W.p-(1-W.ρ)^(j+1)|<ε
  rw [I]
  change W.crossResidual/W.p+W.e+|W.P/W.p-1|<ε at E
  unfold FourthGlobalProfile.e at E
  exact K.trans_lt (by linarith only [L1,F1,E])

#print axioms fourth_profile_family_rank_concentration
end
end HeterogeneousSure
end OrderValue
