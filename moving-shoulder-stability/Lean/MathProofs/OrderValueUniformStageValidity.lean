import MathProofs.OrderValueLowShiftJetActual
import MathProofs.OrderValueJointExcess
namespace OrderValue
open Set Filter Topology MeasureTheory
noncomputable section

def StageLip (F:ℝ→ℝ):Prop:=∀ x y,|F x-F y|≤|x-y|

theorem integral_stage_lip {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (X:Ω→ℝ)(ix:Integrable X P):StageLip (integralStage P X):=by
  have K:stageLE (integralStage P X) (integralStage P X) 0:=integral_stageLE P ix ix (by simp)
  intro x y
  have H:=K x y |x-y| (abs_nonneg _) (by linarith only [le_abs_self (x-y)])
  have H':=K y x |x-y| (abs_nonneg _) (by linarith only [neg_le_abs (x-y)])
  exact abs_le.mpr ⟨by linarith only [H'],by linarith only [H]⟩

theorem stage_max_lip (a:ℝ):StageLip (max a):=by
  intro x y
  apply abs_le.mpr
  constructor
  · have H:max a y≤max a x+|x-y|:=max_le (by linarith only [le_max_left a x,abs_nonneg (x-y)]) (by linarith only [le_max_right a x,neg_le_abs (x-y)])
    linarith
  · have H:max a x≤max a y+|x-y|:=max_le (by linarith only [le_max_left a y,abs_nonneg (x-y)]) (by linarith only [le_max_right a y,le_abs_self (x-y)])
    linarith

theorem stage_mix_lip {F G:ℝ→ℝ}(hF:StageLip F)(hG:StageLip G)
    {w:ℝ}(w0:0≤w)(w1:w≤1):StageLip (fun t=>(1-w)*F t+w*G t):=by
  intro x y
  have H:=hF x y
  have K:=hG x y
  have Eq:(1-w)*F x+w*G x-((1-w)*F y+w*G y)=(1-w)*(F x-F y)+w*(G x-G y):=by ring
  rw [Eq]
  calc
    |(1-w)*(F x-F y)+w*(G x-G y)|≤|(1-w)*(F x-F y)|+|w*(G x-G y)|:=abs_add_le _ _
    _≤|x-y|:=by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr w1),abs_of_nonneg w0]
      nlinarith only [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr w1),mul_le_mul_of_nonneg_left K w0]

theorem spread_lip_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(x e:ℝ)(ep:0<e):
    StageLip (spreadStage x (integralStage P Z) e):=by
  have E:spreadStage x (integralStage P Z) e=integralStage P (fun w=>x+e*Z w):=by
    funext t
    exact spread_stage_actual P Z iz x e t ep
  rw [E]
  exact integral_stage_lip P _ ((integrable_const x).add (iz.const_mul e))

theorem low_shift_stage_lip_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z X:Ω→ℝ)(iz:Integrable Z P)(ix:Integrable X P)(s da lam e:ℝ)(p:ℝ→ℝ)
    (ep:0<e)(pp:0<p e)(p1:p e≤1)(l0:0≤e*lam)(l1:e*lam≤1):
    StageLip (lowShiftMixA s da p (integralStage P Z) (fun t=>lam*fourthExcess P X t) lam e):=by
  have E:lowShiftMixA s da p (integralStage P Z) (fun t=>lam*fourthExcess P X t) lam e=
    fun t=>(1-e*lam)*((1-p e)*integralStage P (fun w=>e*Z w) t+p e*max ((jLo s+e*da)/p e) t)+e*lam*integralStage P X t:=by
    funext t
    rw [lowShift_mixA_actual P Z X iz ix s da lam e t p pp ep]
    ring
  rw [E]
  exact stage_mix_lip (stage_mix_lip (integral_stage_lip P _ (iz.const_mul e)) (stage_max_lip _) pp.le p1) (integral_stage_lip P X ix) l0 l1

theorem middle_high_stage_lip_actual {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (ZL ZC ZH X1 X2:Ω→ℝ)(izL:Integrable ZL P)(izC:Integrable ZC P)(izH:Integrable ZH P)
    (ix1:Integrable X1 P)(ix2:Integrable X2 P)(s dq lam1 lam2 e:ℝ)
    (ep:0<e)(q0:0≤jQ s+e*dq)(q1:jQ s+e*dq≤1)
    (l10:0≤e*lam1)(l11:e*lam1≤1)(l20:0≤e*lam2)(l21:e*lam2≤1):
    StageLip (spreadMixB s dq (integralStage P ZL) (integralStage P ZC) (fun t=>lam1*fourthExcess P X1 t) lam1 e) ∧
    StageLip (spreadMixC (integralStage P ZH) (fun t=>lam2*fourthExcess P X2 t) lam2 e):=by
  constructor
  · have E:spreadMixB s dq (integralStage P ZL) (integralStage P ZC) (fun t=>lam1*fourthExcess P X1 t) lam1 e=
        fun t=>(1-e*lam1)*((1-(jQ s+e*dq))*spreadStage (jLo s) (integralStage P ZL) e t+
           (jQ s+e*dq)*spreadStage (jHi s) (integralStage P ZC) e t)+e*lam1*integralStage P X1 t:=by
          funext t
          unfold spreadMixB
          rw [mixture_stage_actual P X1 ix1]
          rfl
    rw [E]
    exact stage_mix_lip (stage_mix_lip (spread_lip_actual P ZL izL _ _ ep) (spread_lip_actual P ZC izC _ _ ep) q0 q1) (integral_stage_lip P X1 ix1) l10 l11
  · have E:spreadMixC (integralStage P ZH) (fun t=>lam2*fourthExcess P X2 t) lam2 e=
        fun t=>(1-e*lam2)*spreadStage 1 (integralStage P ZH) e t+e*lam2*integralStage P X2 t:=by
          funext t
          unfold spreadMixC
          rw [mixture_stage_actual P X2 ix2]
    rw [E]
    exact stage_mix_lip (spread_lip_actual P ZH izH _ _ ep) (integral_stage_lip P X2 ix2) l20 l21

theorem spread_stage_limit {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(x t:ℝ):
    Tendsto (fun e=>spreadStage x (integralStage P Z) e t) (𝓝[>] (0:ℝ)) (𝓝 (max x t)):=by
  obtain ⟨cp,tl,tr,_,_⟩:=spread_profile_general P Z iz
  rcases lt_trichotomy t x with h|rfl|h
  · rw [max_eq_left h.le]
    exact (rightJet_tail_spread_left tl (rightJet_const t) h).1
  · rw [max_self]
    exact (rightJet_spread_tie cp (rightJet_const t)).1
  · rw [max_eq_right h.le]
    exact (rightJet_tail_spread_right tr (rightJet_const t) h).1

theorem spread_stage_jet_const {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z:Ω→ℝ)(iz:Integrable Z P)(x t:ℝ):
    ∃ d,RightJet (fun e=>spreadStage x (integralStage P Z) e t) (max x t) d:=by
  obtain ⟨cp,tl,tr,_,_⟩:=spread_profile_general P Z iz
  rcases lt_trichotomy t x with h|rfl|h
  · rw [max_eq_left h.le]
    exact ⟨_,rightJet_tail_spread_left tl (rightJet_const t) h⟩
  · rw [max_self]
    exact ⟨_,rightJet_spread_tie cp (rightJet_const t)⟩
  · rw [max_eq_right h.le]
    exact ⟨_,rightJet_tail_spread_right tr (rightJet_const t) h⟩

theorem shifting_stage_limits {Ω:Type*}[MeasurableSpace Ω](P:Measure Ω)[IsProbabilityMeasure P]
    (Z0 ZL ZC ZH X0 X1 X2:Ω→ℝ)
    (iz0:Integrable Z0 P)(izL:Integrable ZL P)(izC:Integrable ZC P)(izH:Integrable ZH P)
    (ix0:Integrable X0 P)(ix1:Integrable X1 P)(ix2:Integrable X2 P)
    (s da dq lam0 lam1 lam2 kap:ℝ)(ap:0<jLo s)(p:ℝ→ℝ)(hp:RightJet p 0 kap)
    (pp:∀ᶠ e in 𝓝[>] (0:ℝ),0<p e)(t:ℝ)(tp:0≤t):
    Tendsto (fun e=>lowShiftMixA s da p (integralStage P Z0) (fun u=>lam0*fourthExcess P X0 u) lam0 e t) (𝓝[>] (0:ℝ)) (𝓝 (jLo s+t)) ∧
    Tendsto (fun e=>spreadMixB s dq (integralStage P ZL) (integralStage P ZC) (fun u=>lam1*fourthExcess P X1 u) lam1 e t) (𝓝[>] (0:ℝ)) (𝓝 (jointStageB s 0 0 0 0 t)) ∧
    Tendsto (fun e=>spreadMixC (integralStage P ZH) (fun u=>lam2*fourthExcess P X2 u) lam2 e t) (𝓝[>] (0:ℝ)) (𝓝 (max 1 t)):=by
  obtain ⟨d0,W0⟩:=spread_stage_jet_const P Z0 iz0 0 t
  rw [max_eq_right tp] at W0
  have K0:=rightJet_lowShift s da ap hp pp (rightJet_const t) W0
  have c0:Continuous (fun u=>lam0*fourthExcess P X0 u):=continuous_const.mul (fourth_excess_continuous P X0 ix0)
  have c1:Continuous (fun u=>lam1*fourthExcess P X1 u):=continuous_const.mul (fourth_excess_continuous P X1 ix1)
  have c2:Continuous (fun u=>lam2*fourthExcess P X2 u):=continuous_const.mul (fourth_excess_continuous P X2 ix2)
  refine ⟨(rightJet_mixStage (rightJet_const t) K0 c0 lam0).1,?_,?_⟩
  · obtain ⟨dL,WL⟩:=spread_stage_jet_const P ZL izL (jLo s) t
    obtain ⟨dC,WC⟩:=spread_stage_jet_const P ZC izC (jHi s) t
    have B:=rightJet_spreadB s dq WL WC
    have J:=(rightJet_mixStage (rightJet_const t) B c1 lam1).1
    simpa [jointStageB] using J
  · obtain ⟨dH,WH⟩:=spread_stage_jet_const P ZH izH 1 t
    exact (rightJet_mixStage (rightJet_const t) WH c2 lam2).1

#print axioms spread_stage_jet_const
#print axioms shifting_stage_limits

#print axioms integral_stage_lip
#print axioms low_shift_stage_lip_actual
#print axioms middle_high_stage_lip_actual
#print axioms spread_stage_limit
end
end OrderValue
