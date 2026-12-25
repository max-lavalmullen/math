import MathProofs.OrderValueActiveSecondOrder.FourthOrderGlobalProfile
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def FourthGlobalProfile.u (Q:FourthGlobalProfile):ℝ:=fourthU Q.m
def FourthGlobalProfile.c (Q:FourthGlobalProfile):ℝ:=fourthC Q.m
def FourthGlobalProfile.k (Q:FourthGlobalProfile):ℕ:=fourthN Q.m
def FourthGlobalProfile.n (Q:FourthGlobalProfile):ℕ:=Q.t/2
def FourthGlobalProfile.pbar (Q:FourthGlobalProfile):ℝ:=Q.p/Q.u^2
def FourthGlobalProfile.Pbar (Q:FourthGlobalProfile):ℝ:=Q.P/Q.u^2
def FourthGlobalProfile.Ybar (Q:FourthGlobalProfile):ℝ:=Q.Y/Q.u^3
def FourthGlobalProfile.Bbar (Q:FourthGlobalProfile):ℝ:=Q.baseline/Q.u^3
def FourthGlobalProfile.Mbar (Q:FourthGlobalProfile):ℝ:=Q.cap/Q.u^2
def FourthGlobalProfile.Tbar (Q:FourthGlobalProfile):ℝ:=(Q.t:ℝ)*Q.u^2
def FourthGlobalProfile.nbar (Q:FourthGlobalProfile):ℝ:=(Q.n:ℝ)*Q.u^2
def FourthGlobalProfile.ν (Q:FourthGlobalProfile):ℝ:=(Q.k:ℝ)*Q.c^5
def FourthGlobalProfile.v (Q:FourthGlobalProfile):ℝ:=1/Q.pbar
def FourthGlobalProfile.h (Q:FourthGlobalProfile):ℝ:=Q.Ybar/Q.pbar
def FourthGlobalProfile.ρ (Q:FourthGlobalProfile):ℝ:=Q.Y/Q.P
def FourthGlobalProfile.Δ (Q:FourthGlobalProfile):ℝ:=(Q.Pbar-Q.pbar)/Q.u
def FourthGlobalProfile.Jbar (Q:FourthGlobalProfile):ℝ:=Q.Mbar/(Q.u*Q.Mbar+Q.Tbar*Q.Ybar)
def FourthGlobalProfile.e (Q:FourthGlobalProfile):ℝ:=Q.err Q.k Q.n/Q.p
def FourthGlobalProfile.tail (Q:FourthGlobalProfile):ℝ:=(1-Q.ρ)^Q.k/Q.u
def FourthGlobalProfile.s (Q:FourthGlobalProfile):ℝ:=(Q.L Q.k-Q.err Q.k Q.n-(Q.p^2/Q.Y-Q.p))/Q.p
def FourthGlobalProfile.τ (Q:FourthGlobalProfile):ℝ:=Q.p*Q.t-1

theorem fourth_family_Pbar_limit (Q:ℕ→FourthGlobalProfile)(b:ℝ)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0)):
    Tendsto (fun i=>(Q i).Pbar) atTop (𝓝 (1/b)) ∧ Tendsto (fun i=>(Q i).Δ) atTop (𝓝 0):=by
  have U:Tendsto (fun i=>(Q i).u) atTop (𝓝 0):=fourthU_limit.comp M
  have L:Tendsto (fun i=>(Q i).pbar-(Q i).Bbar*(Q i).u) atTop (𝓝 (1/b)):=by simpa using P.sub (B.mul U)
  have PP:Tendsto (fun i=>(Q i).Pbar) atTop (𝓝 (1/b)):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L P
    · filter_upwards [valid,M.eventually_gt_atTop 0] with i hi mi
      let S:=Q i
      have up:0<S.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos S.m mi;positivity
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,Ple,Pdiff,_⟩:=hi
      change S.pbar-S.Bbar*S.u≤S.Pbar
      unfold FourthGlobalProfile.pbar FourthGlobalProfile.Bbar FourthGlobalProfile.Pbar
      rw [show S.baseline/S.u^3*S.u=S.baseline/S.u^2 by field_simp [up.ne'] <;> ring,←sub_div]
      exact div_le_div_of_nonneg_right (by change S.p-S.P≤S.baseline at Pdiff;linarith only [Pdiff]) (sq_nonneg _)
    · filter_upwards [valid,M.eventually_gt_atTop 0] with i hi mi
      let S:=Q i
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,Ple,_⟩:=hi
      exact div_le_div_of_nonneg_right Ple (sq_nonneg _)
  refine ⟨PP,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun i=>-(Q i).Bbar) atTop (𝓝 0) by simpa using B.neg) tendsto_const_nhds
  · filter_upwards [valid,M.eventually_gt_atTop 0] with i hi mi
    let S:=Q i
    have up:0<S.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos S.m mi;positivity
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,Ple,Pdiff,_⟩:=hi
    change -S.Bbar≤S.Δ
    unfold FourthGlobalProfile.Δ FourthGlobalProfile.Pbar FourthGlobalProfile.pbar FourthGlobalProfile.Bbar
    rw [←sub_div,div_div]
    have E:S.u^2*S.u=S.u^3:=by ring
    rw [E,←neg_div]
    exact div_le_div_of_nonneg_right (by linarith only [Pdiff]) (pow_nonneg up.le _)
  · filter_upwards [valid,M.eventually_gt_atTop 0] with i hi mi
    let S:=Q i
    have up:0<S.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos S.m mi;positivity
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,Ple,_⟩:=hi
    change S.Δ≤0
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (div_le_div_of_nonneg_right Ple (sq_nonneg _))) up.le

theorem fourth_family_normalized_limits (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(a2:α^2=b)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0)):
    Tendsto (fun i=>(Q i).v) atTop (𝓝 b) ∧ Tendsto (fun i=>(Q i).h) atTop (𝓝 α) ∧
    Tendsto (fun i=>(Q i).Pbar) atTop (𝓝 (1/b)) ∧ Tendsto (fun i=>(Q i).Δ) atTop (𝓝 0) ∧
    Tendsto (fun i=>(Q i).ρ/(Q i).u) atTop (𝓝 α) :=by
  obtain ⟨PB,D⟩:=fourth_family_Pbar_limit Q b M valid P B
  have V:Tendsto (fun i=>(Q i).v) atTop (𝓝 b):=by simpa [FourthGlobalProfile.v,one_div] using P.inv₀ (one_div_ne_zero bp.ne')
  have E:(1/α)/(1/b)=α:=by rw [←a2];field_simp [ap.ne'] <;> ring
  have H:Tendsto (fun i=>(Q i).h) atTop (𝓝 α):=by rw [←E];exact Y.div P (one_div_ne_zero bp.ne')
  refine ⟨V,H,PB,D,?_⟩
  rw [←E]
  apply (Y.div PB (one_div_ne_zero bp.ne')).congr'
  filter_upwards [M.eventually_gt_atTop 0] with i mi
  let Q:=Q i
  have up:0<Q.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos Q.m mi;positivity
  change Q.Ybar/Q.Pbar=Q.ρ/Q.u
  unfold FourthGlobalProfile.Ybar FourthGlobalProfile.Pbar FourthGlobalProfile.ρ
  rw [div_div_div_comm,show Q.u^3/Q.u^2=Q.u by field_simp [up.ne'] <;> ring]

theorem fourth_family_error_limit (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (PB:Tendsto (fun i=>(Q i).Pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0))
    (Cap:Tendsto (fun i=>(Q i).Mbar) atTop (𝓝 (1/b)))
    (T:Tendsto (fun i=>(Q i).Tbar) atTop (𝓝 b)):
    Tendsto (fun i=>(Q i).e) atTop (𝓝 0):=by
  have U:Tendsto (fun i=>(Q i).u) atTop (𝓝 0):=fourthU_limit.comp M
  have C:Tendsto (fun i=>(Q i).c) atTop (𝓝 0):=fourthC_limit.comp M
  have N:Tendsto (fun i=>(Q i).ν) atTop (𝓝 1):=fourthN_scaled_limit.comp M
  have Tn:Tendsto (fun i=>(Q i).nbar) atTop (𝓝 (b/2)):=fourth_half_rank_limit (fun i=>(Q i).t) (fun i=>(Q i).u) b U T
  have JL:Tendsto (fun i=>(Q i).Jbar) atTop (𝓝 ((1/b)/(b*(1/α)))):=by
    have D:=Cap.div ((U.mul Cap).add (T.mul Y)) (by positivity)
    simpa [FourthGlobalProfile.Jbar] using D
  have L:=fourth_global_error_limit (fun i=>(Q i).c) (fun i=>(Q i).ν) (fun i=>(Q i).Bbar)
      (fun i=>(Q i).Jbar) (fun i=>(Q i).Pbar) (fun i=>(Q i).pbar) (fun i=>(Q i).nbar)
      b _ bp C N B JL PB P Tn
  have W:=fourth_window_eventual (fun i=>(Q i).m) (fun i=>(Q i).t) b bp M T
  apply L.congr'
  filter_upwards [valid,W] with i hi wi
  let S:=Q i
  obtain ⟨_,_,_,_,_,_,_,_,pp,Yp,b0,capP,Pp,_,_,_,_⟩:=hi
  have up:0<S.u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos S.m wi.1;positivity
  have cp:0<S.c:=fourthC_pos S.m wi.1
  have c4:S.c^4=S.u:=fourthC_pow S.m
  have mE:(S.m:ℝ)=1/S.c^16:=by rw [show S.c^16=(S.c^4)^4 by ring,c4];unfold FourthGlobalProfile.u fourthU;rw [inv_pow,one_div,inv_inv,fourthW_pow]
  have kE:(S.k:ℝ)=S.ν/S.c^5:=by unfold FourthGlobalProfile.ν;field_simp [cp.ne']
  have nE:(S.n:ℝ)=S.nbar/S.c^8:=by rw [show S.c^8=(S.c^4)^2 by ring,c4];unfold FourthGlobalProfile.nbar;field_simp [up.ne']
  have pE:S.p=S.pbar*S.c^8:=by rw [show S.c^8=(S.c^4)^2 by ring,c4];unfold FourthGlobalProfile.pbar;field_simp [up.ne']
  have PE:S.P=S.Pbar*S.c^8:=by rw [show S.c^8=(S.c^4)^2 by ring,c4];unfold FourthGlobalProfile.Pbar;field_simp [up.ne']
  have BE:S.baseline=S.Bbar*S.c^12:=by rw [show S.c^12=(S.c^4)^3 by ring,c4];unfold FourthGlobalProfile.Bbar;field_simp [up.ne']
  have JE:1/(1+(S.t:ℝ)*(S.Y/S.cap))=S.Jbar*S.c^4:=by
    rw [c4]
    have T0:(S.t:ℝ)=S.Tbar/S.u^2:=by unfold FourthGlobalProfile.Tbar;field_simp [up.ne']
    have Y0:S.Y=S.Ybar*S.u^3:=by unfold FourthGlobalProfile.Ybar;field_simp [up.ne']
    have M0:S.cap=S.Mbar*S.u^2:=by unfold FourthGlobalProfile.Mbar;field_simp [up.ne']
    have MbarP:0<S.Mbar:=div_pos capP (sq_pos_of_pos up)
    have TbarP:0<S.Tbar:=by
      unfold FourthGlobalProfile.Tbar
      have tp:0<(S.t:ℝ):=by exact_mod_cast (show 0<S.t by omega)
      positivity
    have YbarP:0<S.Ybar:=by unfold FourthGlobalProfile.Ybar;positivity
    have H:=fourth_miss_scaled S.u S.Tbar S.Ybar S.Mbar up MbarP TbarP YbarP
    rw [←T0,←Y0,←M0] at H
    exact (div_eq_iff up.ne').mp H
  have dp:0<1-S.ν*S.c^11:=by
    have K:(S.k:ℝ)<S.m:=by exact_mod_cast wi.2.2.2.2
    rw [mE,kE] at K
    have J:=mul_lt_mul_of_pos_right K (pow_pos cp 16)
    field_simp [cp.ne'] at J
    rw [show S.ν*S.c^16/S.c^5=S.ν*S.c^11 by field_simp [cp.ne'] <;> ring] at J
    linarith only [J]
  have ppbar:0<S.pbar:=div_pos pp (sq_pos_of_pos up)
  have npbar:0<S.nbar:=by
    unfold FourthGlobalProfile.nbar
    have np:0<(S.n:ℝ):=by exact_mod_cast wi.2.2.2.1
    positivity
  have E:=fourth_global_error_identity S.c S.ν S.Bbar S.Jbar S.Pbar S.pbar S.nbar cp ppbar npbar dp
  change fourthGlobalErrorScaled S.c S.ν S.Bbar S.Jbar S.Pbar S.pbar S.nbar=S.e
  unfold FourthGlobalProfile.e FourthGlobalProfile.err
  -- Rewrite the four scaled quantities as a single expression, avoiding
  -- rewriting inside definitions of the normalized factors.
  have EB:S.baseline/(1+(S.t:ℝ)*(S.Y/S.cap))=S.Bbar*S.c^12*(S.Jbar*S.c^4):=by
    rw [←mul_one_div,JE,BE]
  rw [←E]
  rw [←kE,←mE,←nE,←pE,←PE,←BE,←JE]
  ring

#print axioms fourth_family_Pbar_limit
#print axioms fourth_family_normalized_limits
#print axioms fourth_family_error_limit
end
end HeterogeneousSure
end OrderValue
