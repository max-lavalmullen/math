import MathProofs.OrderValueRateJetStage
namespace OrderValue
open Filter Set Topology MeasureTheory
noncomputable section

def lowShiftStage (s da:ℝ)(p p0:ℝ→ℝ)(e t:ℝ):ℝ:=
  if p e=0 then jointStageA s da e t else
  p e*max ((jLo s+e*da)/p e) t+(1-p e)*spreadStage 0 p0 e t

def lowShiftMixA (s da:ℝ)(p p0 U:ℝ→ℝ)(lam:ℝ):ℝ→ℝ→ℝ:=
  mixStage (lowShiftStage s da p p0) U lam

theorem rightJet_lowShift {f p p0:ℝ→ℝ}{v d d0 kap:ℝ}(s da:ℝ)(a0:0<jLo s)
    (hp:RightJet p 0 kap)(pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)(hf:RightJet f v d)
    (h0:RightJet (fun e=>spreadStage 0 p0 e (f e)) v d0):
    RightJet (fun e=>lowShiftStage s da p p0 e (f e)) (jLo s+v) (da+d0-kap*v):=by
  have P:=rightJet_mul hp hf
  have Q:=rightJet_sub (rightJet_const 1) hp
  have J:=rightJet_add (rightJet_affine (jLo s) da) (rightJet_mul Q h0)
  have J':RightJet (fun e=>jLo s+e*da+(1-p e)*spreadStage 0 p0 e (f e)) (jLo s+v) (da+d0-kap*v):=by
    convert J using 1 <;> ring
  have A:=rightJet_affine (jLo s) da
  have K:∀ᶠ e in 𝓝[>] (0:ℝ),p e*f e<jLo s+e*da:=
    P.1.eventually_lt A.1 (by simpa using a0)
  have Eq:∀ᶠ e in 𝓝[>] (0:ℝ),
    jLo s+e*da+(1-p e)*spreadStage 0 p0 e (f e)=lowShiftStage s da p p0 e (f e):=by
    filter_upwards [K,pp] with e h pe
    have H:f e≤(jLo s+e*da)/p e:=(le_div_iff₀ pe).mpr (by nlinarith only [h])
    rw [lowShiftStage,if_neg (ne_of_gt pe),max_eq_left H]
    field_simp [ne_of_gt pe] <;> ring
  refine ⟨J'.1.congr' Eq,J'.2.congr' ?_⟩
  filter_upwards [Eq] with e h
  change ((jLo s+e*da+(1-p e)*spreadStage 0 p0 e (f e))-(jLo s+v))/e=
    (lowShiftStage s da p p0 e (f e)-(jLo s+v))/e
  rw [h]

theorem lowShift_profile_zero_one {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(nz:∀ᵐ w ∂P,0≤Z w):
    let p:=integralStage P Z
    let m:=∫ w,Z w ∂P
    p 0=m ∧ 0≤m ∧ m≤p 1 ∧ 1≤p 1 ∧ p 1≤m+1:=by
  have m0:0≤∫ w,Z w ∂P:=integral_nonneg_of_ae nz
  have E:integralStage P Z 0=∫ w,Z w ∂P:=by
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [nz] with w hw
    exact max_eq_left hw
  obtain ⟨_,_,_,M,T⟩:=spread_profile_general P Z iz
  refine ⟨E,m0,M 1,T 1,?_⟩
  rw [fourth_excess_stage P Z iz]
  have K:=fourth_excess_antitone P Z iz (show (0:ℝ)≤1 by norm_num)
  rw [fourth_excess_mean P Z nz] at K
  linarith

theorem lowShift_stage_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(s da:ℝ)(p:ℝ→ℝ)(e t:ℝ)(pp:0<p e)(ep:0<e):
    lowShiftStage s da p (integralStage P Z) e t=
      p e*max ((jLo s+e*da)/p e) t+(1-p e)*integralStage P (fun w=>e*Z w) t:=by
  rw [lowShiftStage,if_neg (ne_of_gt pp),spread_stage_actual P Z iz 0 e t ep]
  simp

#print axioms rightJet_lowShift
#print axioms lowShift_profile_zero_one
#print axioms lowShift_stage_actual
end
end OrderValue
