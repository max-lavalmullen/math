import MathProofs.OrderValueActiveSecondOrder.FourthOrderRankConcentration
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Once the early window is saturated, monotonicity and the actual
full-rank cap extend the approximation to every rank at once. -/
theorem fourth_profile_uniform_all_ranks (Q:ℕ→FourthGlobalProfile)(b α:ℝ)(bp:0<b)(ap:0<α)(a2:α^2=b)
    (M:Tendsto (fun i=>(Q i).m) atTop atTop)
    (valid:∀ᶠ i in atTop,(Q i).valid)
    (P:Tendsto (fun i=>(Q i).pbar) atTop (𝓝 (1/b)))
    (Y:Tendsto (fun i=>(Q i).Ybar) atTop (𝓝 (1/α)))
    (B:Tendsto (fun i=>(Q i).Bbar) atTop (𝓝 0))
    (Cap:Tendsto (fun i=>(Q i).Mbar) atTop (𝓝 (1/b)))
    (T:Tendsto (fun i=>(Q i).Tbar) atTop (𝓝 b))
    (cap:∀ᶠ i in atTop,∀ j:ℕ,(Q i).inc j≤(Q i).cap)
    (uniform:∀ ε:ℝ,0<ε → ∀ᶠ i in atTop,∀ j<(Q i).k,
      |((Q i).p-(Q i).inc j)/(Q i).p-(1-(Q i).ρ)^(j+1)|<ε):
    ∀ ε:ℝ,0<ε → ∀ᶠ i in atTop,∀ j:ℕ,
      |((Q i).p-(Q i).inc j)/(Q i).p-(1-(Q i).ρ)^(j+1)|<ε:=by
  obtain ⟨_,_,_,_,ρ⟩:=fourth_family_normalized_limits Q b α bp ap a2 M valid P Y B
  have U:=fourthU_limit.comp M
  have bounds:∀ᶠ i in atTop,0<(Q i).ρ ∧ (Q i).ρ≤1:=by
    filter_upwards [valid] with i hi
    obtain ⟨_,_,_,_,_,_,_,_,_,Yp,_,_,Pp,YP,_⟩:=hi
    exact ⟨div_pos Yp Pp,(div_le_one Pp).mpr YP⟩
  have tail:=fourth_window_tail_limit (fun i=>(Q i).m) (fun i=>(Q i).ρ) α ap M ρ bounds
  have T0:Tendsto (fun i=>(1-(Q i).ρ)^((Q i).k)) atTop (𝓝 0):=by
    apply (show Tendsto (fun i=>(1-(Q i).ρ)^((Q i).k)/(Q i).u*(Q i).u) atTop (𝓝 0) by simpa using tail.mul U).congr'
    filter_upwards [M.eventually_gt_atTop 0] with i mi
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mi;positivity
    field_simp [up.ne']
  have CR:Tendsto (fun i=>(Q i).cap/(Q i).p) atTop (𝓝 1):=by
    apply (show Tendsto (fun i=>(Q i).Mbar/(Q i).pbar) atTop (𝓝 1) by simpa [bp.ne'] using Cap.div P (one_div_ne_zero bp.ne')).congr'
    filter_upwards [M.eventually_gt_atTop 0] with i mi
    have up:0<(Q i).u:=by unfold FourthGlobalProfile.u fourthU;have:=fourthW_pos (Q i).m mi;positivity
    unfold FourthGlobalProfile.Mbar FourthGlobalProfile.pbar
    rw [div_div_div_comm,div_self (pow_ne_zero _ up.ne'),div_one]
  have CR0:Tendsto (fun i=>|(Q i).cap/(Q i).p-1|) atTop (𝓝 0):=by simpa using (CR.sub (tendsto_const_nhds (x:=(1:ℝ)))).abs
  have win:=fourth_window_eventual (fun i=>(Q i).m) (fun i=>(Q i).t) b bp M T
  intro ε ep
  filter_upwards [valid,bounds,win,cap,uniform (ε/3) (by linarith),T0.eventually_lt_const (show 0<ε/3 by linarith),CR0.eventually_lt_const (show 0<ε/3 by linarith)] with i hi RB wi capU IU tailU capB
  let W:=Q i
  have pp:0<W.p:=hi.2.2.2.2.2.2.2.2.1
  have mono:Monotone W.inc:=hi.2.2.2.2.1
  have kp:0<W.k:=by change 0<fourthN W.m;exact lt_of_lt_of_le (by norm_num:0<16) wi.2.1
  have R0:0≤1-W.ρ:=sub_nonneg.mpr RB.2
  have R1:1-W.ρ≤1:=by linarith only [RB.1]
  intro j
  by_cases hj:j<W.k
  · exact (IU j hj).trans (by linarith)
  · have K:=IU (W.k-1) (show W.k-1<W.k by omega)
    rw [show W.k-1+1=W.k by omega] at K
    have upper: (W.p-W.inc j)/W.p≤(W.p-W.inc (W.k-1))/W.p:=by
      exact div_le_div_of_nonneg_right (sub_le_sub_left (mono (by omega)) _) pp.le
    have lower:1-W.cap/W.p≤(W.p-W.inc j)/W.p:=by
      have E:1-W.cap/W.p=(W.p-W.cap)/W.p:=by field_simp [pp.ne'] <;> ring
      rw [E]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (capU j) _) pp.le
    have tailJ:(1-W.ρ)^(j+1)≤(1-W.ρ)^W.k:=pow_le_pow_of_le_one R0 R1 (by omega)
    have tail0:0≤(1-W.ρ)^(j+1):=pow_nonneg R0 _
    have c0:=le_abs_self (W.cap/W.p-1)
    have K0: (W.p-W.inc (W.k-1))/W.p-(1-W.ρ)^W.k<ε/3:=(abs_lt.mp K).2
    change (1-W.ρ)^W.k<ε/3 at tailU
    change |W.cap/W.p-1|<ε/3 at capB
    change |(W.p-W.inc j)/W.p-(1-W.ρ)^(j+1)|<ε
    exact abs_lt.mpr ⟨by linarith only [lower,tailJ,tailU,capB,c0,ep],by linarith only [K0,upper,tail0,tailU,ep]⟩

#print axioms fourth_profile_uniform_all_ranks
end
end HeterogeneousSure
end OrderValue
