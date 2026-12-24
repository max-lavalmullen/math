import MathProofs.OrderValueLowShiftJetFinal
import MathProofs.OrderValueRateSpreadJetActual
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section
theorem fourth_low_shift_ratio_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X0 X1 X2 Y:Ω→ℝ)(ix0:Integrable X0 P)(ix1:Integrable X1 P)(ix2:Integrable X2 P)
    (iy:Integrable Y P)(ny:∀ᵐ w ∂P,0≤Y w)(my:0<∫ w,Y w ∂P)
    (lam0 lam1 lam2:ℝ)(l0:0≤lam0)(l1:0≤lam1)(l2:0≤lam2)(da dq kap:ℝ)(p:ℝ→ℝ)(hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)(Z0 ZL ZC ZH:Ω→ℝ)(iz0:Integrable Z0 P)(nz0:∀ᵐ w ∂P,0≤Z0 w)(izL:Integrable ZL P)(izC:Integrable ZC P)(izH:Integrable ZH P):
    let s:=Real.sqrt (102:ℝ)
    let g:=fun t=>fourthExcess P Y t/(∫ w,Y w ∂P)
    let U0:=fun t=>lam0*fourthExcess P X0 t
    let U1:=fun t=>lam1*fourthExcess P X1 t
    let U2:=fun t=>lam2*fourthExcess P X2 t
    let p0:=integralStage P Z0
    let pL:=integralStage P ZL
    let pC:=integralStage P ZC
    let pH:=integralStage P ZH
    let H:=fun e=>h4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
    let R:=fun e=>r4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
    ∃ d:ℝ,jointMargin≤d ∧
      Tendsto (fun e=>(H e-jointRho*R e)/e) (𝓝[>] (0:ℝ)) (𝓝 d) ∧
      Tendsto (fun e=>(H e/R e-jointRho)/e) (𝓝[>] (0:ℝ)) (𝓝 (d/jointR0)) ∧
      (∀ᶠ e in 𝓝[>] (0:ℝ),0<R e ∧ jointRho<H e/R e):=by
  let s:=Real.sqrt (102:ℝ)
  let g:=fun t=>fourthExcess P Y t/(∫ w,Y w ∂P)
  let U0:=fun t=>lam0*fourthExcess P X0 t
  let U1:=fun t=>lam1*fourthExcess P X1 t
  let U2:=fun t=>lam2*fourthExcess P X2 t
  let p0:=integralStage P Z0
  let pL:=integralStage P ZL
  let pC:=integralStage P ZC
  let pH:=integralStage P ZH
  let dl:=∫ w,ZL w ∂P
  let dc:=∫ w,ZC w ∂P
  let dh:=∫ w,ZH w ∂P
  let H:=fun e=>h4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
  let R:=fun e=>r4F (lowShiftMixA s da p p0 U0 lam0 e) (spreadMixB s dq pL pC U1 lam1 e) (spreadMixC pH U2 lam2 e) (jointStageD g e)
  obtain ⟨C,V,A,N,Z⟩:=fourth_normalized_excess_properties P Y iy ny my
  obtain ⟨C0,A0,V0,N0,L0⟩:=mixture_excess_properties P X0 ix0 lam0 l0
  obtain ⟨C1,A1,V1,N1,L1⟩:=mixture_excess_properties P X1 ix1 lam1 l1
  obtain ⟨C2,A2,V2,N2,L2⟩:=mixture_excess_properties P X2 ix2 lam2 l2
  obtain ⟨cpL,tlL,trL,pmL,ptL⟩:=spread_profile_general P ZL izL
  obtain ⟨cpC,tlC,trC,pmC,ptC⟩:=spread_profile_general P ZC izC
  obtain ⟨cpH,tlH,trH,pmH,ptH⟩:=spread_profile_general P ZH izH
  obtain ⟨cp0,_,tr0,_,_⟩:=spread_profile_general P Z0 iz0
  obtain ⟨h0,m0,h01,h11,h10⟩:=lowShift_profile_zero_one P Z0 iz0 nz0
  have p00:0≤p0 0:=by change 0≤ integralStage P Z0 0; rw [h0];exact m0
  have p01:p0 0≤p0 1:=by change integralStage P Z0 0≤ integralStage P Z0 1;rw [h0];exact h01
  have p10:p0 1≤p0 0+1:=by change integralStage P Z0 1≤ integralStage P Z0 0+1;rw [h0];exact h10
  obtain ⟨d,hd,hG,hR⟩:=fourth_low_shift_right_gap g C Z A (fun t _=>N t) V U0 U1 U2 lam0 lam1 lam2 C0 C1 C2 A0 A1 A2 V0 V1 V2 N0 N1 N2 L0 L1 L2 da dl dc dq dh kap p p0 hp pp cp0 tr0 p00 p01 h11 p10 pL pC pH cpL cpC cpH tlL trL tlC trC tlH trH pmL ptL pmC ptC pmH ptH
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




theorem lowShift_mixA_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z X:Ω→ℝ)(iz:Integrable Z P)(ix:Integrable X P)(s da lam e t:ℝ)(p:ℝ→ℝ)
    (pp:0<p e)(ep:0<e):
    lowShiftMixA s da p (integralStage P Z) (fun t=>lam*fourthExcess P X t) lam e t=
      (1-e*lam)*(p e*max ((jLo s+e*da)/p e) t+(1-p e)*integralStage P (fun w=>e*Z w) t)+
      e*lam*integralStage P X t:=by
  unfold lowShiftMixA
  rw [mixture_stage_actual P X ix,lowShift_stage_actual P Z iz _ _ _ _ _ pp ep]

#print axioms fourth_low_shift_ratio_actual
#print axioms lowShift_mixA_actual
end
end OrderValue
