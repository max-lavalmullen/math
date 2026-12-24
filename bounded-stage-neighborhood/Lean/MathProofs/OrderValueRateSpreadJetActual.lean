import MathProofs.OrderValueRateSpreadJetFinal
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section
theorem fourth_rate_spread_ratio_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X0 X1 X2 Y:Ω→ℝ)(ix0:Integrable X0 P)(ix1:Integrable X1 P)(ix2:Integrable X2 P)
    (iy:Integrable Y P)(ny:∀ᵐ w ∂P,0≤Y w)(my:0<∫ w,Y w ∂P)
    (lam0 lam1 lam2:ℝ)(l0:0≤lam0)(l1:0≤lam1)(l2:0≤lam2)(da dq kap:ℝ)(p:ℝ→ℝ)(hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)(ZL ZC ZH:Ω→ℝ)(izL:Integrable ZL P)(izC:Integrable ZC P)(izH:Integrable ZH P):
    let s:=Real.sqrt (102:ℝ)
    let g:=fun t=>fourthExcess P Y t/(∫ w,Y w ∂P)
    let U0:=fun t=>lam0*fourthExcess P X0 t
    let U1:=fun t=>lam1*fourthExcess P X1 t
    let U2:=fun t=>lam2*fourthExcess P X2 t
    let pL:=integralStage P ZL
    let pC:=integralStage P ZC
    let pH:=integralStage P ZH
    let H:=fun e=>h4F (rateMixA s da p U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
    let R:=fun e=>r4F (rateMixA s da p U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
    ∃ d:ℝ,jointMargin≤d ∧
      Tendsto (fun e=>(H e-jointRho*R e)/e) (𝓝[>] (0:ℝ)) (𝓝 d) ∧
      Tendsto (fun e=>(H e/R e-jointRho)/e) (𝓝[>] (0:ℝ)) (𝓝 (d/jointR0)) ∧
      (∀ᶠ e in 𝓝[>] (0:ℝ),0<R e ∧ jointRho<H e/R e):=by
  let s:=Real.sqrt (102:ℝ)
  let g:=fun t=>fourthExcess P Y t/(∫ w,Y w ∂P)
  let U0:=fun t=>lam0*fourthExcess P X0 t
  let U1:=fun t=>lam1*fourthExcess P X1 t
  let U2:=fun t=>lam2*fourthExcess P X2 t
  let pL:=integralStage P ZL
  let pC:=integralStage P ZC
  let pH:=integralStage P ZH
  let dl:=∫ w,ZL w ∂P
  let dc:=∫ w,ZC w ∂P
  let dh:=∫ w,ZH w ∂P
  let H:=fun e=>h4F (rateMixA s da p U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
  let R:=fun e=>r4F (rateMixA s da p U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
  obtain ⟨C,V,A,N,Z⟩:=fourth_normalized_excess_properties P Y iy ny my
  obtain ⟨C0,A0,V0,N0,L0⟩:=mixture_excess_properties P X0 ix0 lam0 l0
  obtain ⟨C1,A1,V1,N1,L1⟩:=mixture_excess_properties P X1 ix1 lam1 l1
  obtain ⟨C2,A2,V2,N2,L2⟩:=mixture_excess_properties P X2 ix2 lam2 l2
  obtain ⟨cpL,tlL,trL,pmL,ptL⟩:=spread_profile_general P ZL izL
  obtain ⟨cpC,tlC,trC,pmC,ptC⟩:=spread_profile_general P ZC izC
  obtain ⟨cpH,tlH,trH,pmH,ptH⟩:=spread_profile_general P ZH izH
  obtain ⟨d,hd,hG,hR⟩:=fourth_rate_spread_right_gap g C Z A (fun t _=>N t) V U0 U1 U2 lam0 lam1 lam2 C0 C1 C2 A0 A1 A2 V0 V1 V2 N0 N1 N2 L0 L1 L2 da dl dc dq dh kap p hp pp pL pC pH cpL cpC cpH tlL trL tlC trC tlH trH pmL ptL pmC ptC pmH ptH
  have hR':Tendsto R (𝓝[>] (0:ℝ)) (𝓝 jointR0):=hR
  have hG':Tendsto (fun e=>(H e-jointRho*R e)/e) (𝓝[>] (0:ℝ)) (𝓝 d):=hG
  refine ⟨d,hd,hG',fourth_joint_ratio_from_gap hR' hG',?_⟩
  have hr:s^2=102:=Real.sq_sqrt (by norm_num)
  have s0:0≤s:=Real.sqrt_nonneg _
  have sup:s<13:=by
    by_contra! h
    nlinarith only [hr,h,s0,mul_nonneg s0 (show 0≤s-13 by linarith)]
  have cp:0<jointMargin:=by unfold jointMargin;change 0<(27-2*s)/321;linarith
  have dp:0<d:=lt_of_lt_of_le cp hd
  filter_upwards [hR'.eventually_const_lt jointR0_pos,hG'.eventually_const_lt dp,self_mem_nhdsWithin] with e h h' he
  have ep:0<e:=he
  have G:0<H e-jointRho*R e:=(div_pos_iff_of_pos_right ep).mp h'
  exact ⟨h,(lt_div_iff₀ h).mpr (by linarith only [G])⟩



/-- Stage correspondence for an arbitrary real integrable spread and arbitrary
integrable contamination mixed into the middle offer. All continuation strikes
in the nonnegative-offer problem are nonnegative. -/
theorem clipped_spread_mixB_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (XL XC X:Ω→ℝ)(iL:Integrable XL P)(iC:Integrable XC P)(ix:Integrable X P)(s dq lam e t:ℝ)
    (ep:0<e)(tp:0≤t):
    spreadMixB s dq (integralStage P XL) (integralStage P XC)
      (fun t=>lam*fourthExcess P X t) lam e t =
      (1-e*lam)*((1-(jQ s+e*dq))*integralStage P (fun w=>max (jLo s+e*XL w) 0) t+
                 (jQ s+e*dq)*integralStage P (fun w=>max (jHi s+e*XC w) 0) t)+
                 e*lam*integralStage P X t:=by
  unfold spreadMixB
  rw [mixture_stage_actual P X ix]
  unfold spreadStageB
  rw [clipped_spread_stage_actual P XL iL _ e t ep tp,clipped_spread_stage_actual P XC iC _ e t ep tp]

theorem clipped_spread_mixC_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (XH X:Ω→ℝ)(iH:Integrable XH P)(ix:Integrable X P)(lam e t:ℝ)
    (ep:0<e)(tp:0≤t):
    spreadMixC (integralStage P XH) (fun t=>lam*fourthExcess P X t) lam e t =
      (1-e*lam)*integralStage P (fun w=>max (1+e*XH w) 0) t+
      e*lam*integralStage P X t:=by
  unfold spreadMixC
  rw [mixture_stage_actual P X ix,clipped_spread_stage_actual P XH iH _ e t ep tp]

theorem rate_mixA_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(s da lam e t:ℝ)(p:ℝ→ℝ)(pp:0<p e)(ht:0≤t):
    rateMixA s da p (fun t=>lam*fourthExcess P X t) lam e t=
      (1-e*lam)*(p e*max ((jLo s+e*da)/p e) t+(1-p e)*max 0 t)+e*lam*integralStage P X t:=by
  unfold rateMixA
  rw [mixture_stage_actual P X ix,rareRate_stage_actual _ _ _ _ _ pp ht]

/-- Every clipped shift is integrable and nonnegative. -/
theorem clipped_shift_integrable {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(x e:ℝ):
    Integrable (fun w=>max (x+e*Z w) 0) P ∧ ∀ᵐ w ∂P,0≤max (x+e*Z w) 0:=by
  exact ⟨integrable_stage_max P ((integrable_const x).add (iz.const_mul e)) 0,Eventually.of_forall (fun _=>le_max_right _ _)⟩

theorem mixture_eventual_parameters (M:ℝ)(hM:0<M)(da dl dc dq dh lam0 lam1 lam2:ℝ)
    (l0:0≤lam0)(l1:0≤lam1)(l2:0≤lam2):
    let s:=Real.sqrt (102:ℝ)
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e ∧ e<1 ∧ e<M ∧
      0<jLo s+e*da ∧ 0<jLo s+e*dl ∧ jLo s+e*dl<jHi s+e*dc ∧
      0<jQ s+e*dq ∧ jQ s+e*dq<1 ∧
      0<1+e*dh ∧ 0≤e*lam0 ∧ e*lam0<1 ∧
      0≤e*lam1 ∧ e*lam1<1 ∧ 0≤e*lam2 ∧ e*lam2<1:=by
  have E:Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have H:=(rightJet_affine 1 dh).1.eventually_const_lt (show (0:ℝ)<1 by norm_num)
  have L0:=(E.mul_const lam0).eventually_lt_const (show 0*lam0<1 by norm_num)
  have L1:=(E.mul_const lam1).eventually_lt_const (show 0*lam1<1 by norm_num)
  have L2:=(E.mul_const lam2).eventually_lt_const (show 0*lam2<1 by norm_num)
  filter_upwards [fourth_joint_eventual_parameters M hM da dl dc dq,H,L0,L1,L2] with e h hh h0 h1 h2
  rcases h with ⟨ep,e1,em,ap,lp,lh,qp,q1⟩
  exact ⟨ep,e1,em,ap,lp,lh,qp,q1,hh,mul_nonneg ep.le l0,h0,mul_nonneg ep.le l1,h1,mul_nonneg ep.le l2,h2⟩

theorem mixture_zero_A (s da e t:ℝ):
    mixStageA s da (fun _=>0) 0 e t=jointStageARare s da e t:=by
  simp [mixStageA,mixStage]

theorem spread_deterministic (x d e t:ℝ)(ep:0<e):
    spreadStage x (fun y=>max d y) e t=max (x+e*d) t:=by
  rw [spreadStage,if_neg (ne_of_gt ep)]
  rcases le_total d ((t-x)/e) with h|h
  · rw [max_eq_right h,max_eq_right (by have W: d*e≤t-x:=(le_div_iff₀ ep).mp h;linarith only [W,mul_comm d e])]
    field_simp [ne_of_gt ep] <;> ring
  · rw [max_eq_left h,max_eq_left (by have W:t-x≤d*e:=(div_le_iff₀ ep).mp h;linarith only [W,mul_comm d e])]

theorem spread_zero_B (s dl dc dq e:ℝ)(ep:0<e):
    spreadMixB s dq (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0 e=jointStageB s dl dc dq e:=by
  funext t
  unfold spreadMixB mixStage spreadStageB jointStageB
  simp only [zero_mul,add_zero,mul_zero]
  rw [spread_deterministic _ _ _ _ ep,spread_deterministic _ _ _ _ ep]

theorem spread_zero_C (e:ℝ)(ep:0<e):
    spreadMixC (fun t=>max 0 t) (fun _=>0) 0 e=jointStageC e:=by
  funext t
  unfold spreadMixC mixStage jointStageC
  simp [spread_deterministic _ _ _ _ ep]

theorem fourth_spread_ratio_sharp_witness:
    let s:=Real.sqrt (102:ℝ)
    let a:=jLo s
    let da:ℝ:= -a/2
    let dl:ℝ:=(1-a)/2
    let dc:ℝ:= -a/4
    let dq:ℝ:=0
    let g:=fun t:ℝ=>max (1-t/(a/2)) 0
    let H:=fun e=>h4F (mixStageA s da (fun _=>0) 0 e) (spreadMixB s dq (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0 e) (spreadMixC (fun t=>max 0 t) (fun _=>0) 0 e) (jointStageD g e)
    let R:=fun e=>r4F (mixStageA s da (fun _=>0) 0 e) (spreadMixB s dq (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0 e) (spreadMixC (fun t=>max 0 t) (fun _=>0) 0 e) (jointStageD g e)
    Tendsto (fun e=>(H e/R e-jointRho)/e) (𝓝[>] (0:ℝ)) (𝓝 (jointMargin/jointR0)):=by
  dsimp only
  apply fourth_joint_rare_ratio_sharp_witness.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have ep:0<e:=he
  have A (s da e:ℝ):mixStageA s da (fun _=>0) 0 e=jointStageARare s da e:=by funext t;exact mixture_zero_A s da e t
  rw [A,spread_zero_B _ _ _ _ _ ep,spread_zero_C _ ep]

theorem fourth_rate_spread_ratio_sharp_witness:
    let s:=Real.sqrt (102:ℝ)
    let a:=jLo s
    let da:ℝ:= -a/2
    let dl:ℝ:=(1-a)/2
    let dc:ℝ:= -a/4
    let dq:ℝ:=0
    let g:=fun t:ℝ=>max (1-t/(a/2)) 0
    let H:=fun e=>h4F (rateMixA s da (fun e=>e^2) (fun _=>0) 0 e) (spreadMixB s dq (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0 e) (spreadMixC (fun t=>max 0 t) (fun _=>0) 0 e) (jointStageD g e)
    let R:=fun e=>r4F (rateMixA s da (fun e=>e^2) (fun _=>0) 0 e) (spreadMixB s dq (fun t=>max dl t) (fun t=>max dc t) (fun _=>0) 0 e) (spreadMixC (fun t=>max 0 t) (fun _=>0) 0 e) (jointStageD g e)
    Tendsto (fun e=>(H e/R e-jointRho)/e) (𝓝[>] (0:ℝ)) (𝓝 (jointMargin/jointR0)):=by
  dsimp only
  have E (s da e:ℝ):rateMixA s da (fun e=>e^2) (fun _=>0) 0 e=mixStageA s da (fun _=>0) 0 e:=by
    funext t
    unfold rateMixA mixStageA mixStage
    rw [rareRate_square]
  simpa only [E] using fourth_spread_ratio_sharp_witness

/-- The probability and mean conditions for the actual four laws hold eventually. -/
theorem rate_eventual_law_parameters (M:ℝ)(hM:0<M)(da dq lam0 lam1 lam2 kap:ℝ)
    (l0:0≤lam0)(l1:0≤lam1)(l2:0≤lam2)(p:ℝ→ℝ)
    (hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e):
    let s:=Real.sqrt (102:ℝ)
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e ∧ 0<p e ∧ p e<1 ∧ 0<e/M ∧ e/M<1 ∧
      0<(jLo s+e*da)/p e ∧ 0<jQ s+e*dq ∧ jQ s+e*dq<1 ∧
      0≤e*lam0 ∧ e*lam0<1 ∧ 0≤e*lam1 ∧ e*lam1<1 ∧ 0≤e*lam2 ∧ e*lam2<1:=by
  filter_upwards [mixture_eventual_parameters M hM da 0 0 dq 0 lam0 lam1 lam2 l0 l1 l2,
    (rareRate_eventual_probability hp pp).1] with e h h'
  rcases h with ⟨ep,e1,em,ap,lp,lh,qp,q1,hp',l0',l0'',l1',l1'',l2',l2''⟩
  exact ⟨ep,h'.1,h'.2,div_pos ep hM,(div_lt_one hM).mpr em,div_pos ap h'.1,qp,q1,l0',l0'',l1',l1'',l2',l2''⟩

theorem integral_stage_dominates {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P)(t:ℝ):t ≤ integralStage P X t:=
  (spread_profile_general P X ix).2.2.2.2 t

theorem weighted_stage_dominates (t L R w:ℝ)(hL:t≤L)(hR:t≤R)(w0:0≤w)(w1:w≤1):
    t≤(1-w)*L+w*R:=by
  have a:=mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr w1)
  have b:=mul_le_mul_of_nonneg_left hR w0
  linarith only [a,b]

#print axioms rate_eventual_law_parameters
#print axioms integral_stage_dominates
#print axioms weighted_stage_dominates
#print axioms mixture_eventual_parameters
#print axioms fourth_spread_ratio_sharp_witness
#print axioms fourth_rate_spread_ratio_sharp_witness
#print axioms fourth_rate_spread_ratio_actual
#print axioms clipped_spread_mixB_actual
#print axioms clipped_spread_mixC_actual
#print axioms rate_mixA_actual
#print axioms clipped_shift_integrable
end
end OrderValue
