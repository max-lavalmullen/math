import MathProofs.OrderValueActiveSecondOrder.ThirdOrderActualSharpPrice
namespace OrderValue
namespace HeterogeneousSure
open MeasureTheory Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- The stage defect is precisely the truncated first moment, also for
non-atomic probability laws. -/
theorem stageDefect_eq_truncated_mean {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(ix:Integrable X P)
    (px:∀ᵐ ω ∂P,0≤X ω)(d:ℝ):
    stageDefect (integralStage P X) d= ∫ ω,min (X ω) d ∂P:=by
  have E:(fun ω=>min (X ω) d)=(fun ω=>X ω+d-max (X ω) d):=by
    funext ω;rcases le_total (X ω) d with H|H
    · rw [min_eq_left H,max_eq_right H];ring
    · rw [min_eq_right H,max_eq_left H];ring
  have I:=integrable_stage_max P ix d
  rw [E]
  have L:(∫ ω,X ω+d-max (X ω) d ∂P)=(∫ ω,X ω+d ∂P)-(∫ ω,max (X ω) d ∂P):=by
    simpa only [Pi.add_apply] using integral_sub (ix.add (integrable_const d)) I
  have R:(∫ ω,X ω+d ∂P)=(∫ ω,X ω ∂P)+(∫ _ : Ω,d ∂P):=integral_add ix (integrable_const d)
  rw [L,R,integral_const]
  unfold stageDefect integralStage
  have M:(∫ ω,max (X ω) 0 ∂P)=∫ ω,X ω ∂P:=integral_congr_ae (px.mono fun ω z=>max_eq_left z)
  rw [M]
  simp [measureReal_def]

theorem stageDefect_probability_bound {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)(ix:Integrable X P)
    (px:∀ᵐ ω ∂P,0≤X ω)(d ε:ℝ)(dp:0<d)(ep:0<ε)(e1:ε≤1):
    P.real {ω|ε*d≤X ω}≤stageDefect (integralStage P X) d/d/ε:=by
  let S: Set Ω:={ω|ε*d≤X ω}
  have hs:MeasurableSet S:=measurableSet_le measurable_const hx
  have E:(fun ω=>min (X ω) d)=(fun ω=>X ω+d-max (X ω) d):=by
    funext ω;rcases le_total (X ω) d with H|H
    · rw [min_eq_left H,max_eq_right H];ring
    · rw [min_eq_right H,max_eq_left H];ring
  have J:Integrable (fun ω=>min (X ω) d) P:=by
    rw [E];exact (ix.add (integrable_const d)).sub (integrable_stage_max P ix d)
  have H:∀ᵐ ω ∂P,S.indicator (fun _=>ε*d) ω≤min (X ω) d:=by
    filter_upwards [px] with ω h
    by_cases hS:ω∈S
    · rw [Set.indicator_of_mem hS]
      exact le_min hS (by nlinarith only [mul_le_mul_of_nonneg_right e1 dp.le])
    · rw [Set.indicator_of_notMem hS];exact le_min h dp.le
  have L:=integral_mono_ae ((integrable_const (ε*d)).indicator hs) J H
  rw [integral_indicator_const _ hs,smul_eq_mul,←stageDefect_eq_truncated_mean P X ix px d] at L
  apply (le_div_iff₀ ep).mpr
  apply (le_div_iff₀ dp).mpr
  linarith only [L,show P.real S*ε*d=P.real S*(ε*d) by ring]

/-- Sharp third-order families have vanishing scaled probability of
hitting any fixed positive fraction of the active deficit. -/
theorem rare_spike_probability_limit {Ω:ℕ→Type*}[∀ n,MeasurableSpace (Ω n)]
    (P:∀ n,Measure (Ω n))[∀ n,IsProbabilityMeasure (P n)](X:∀ n,Ω n→ℝ)
    (hx:∀ n,Measurable (X n))(ix:∀ n,Integrable (X n) (P n))
    (px:∀ n,∀ᵐ ω ∂P n,0≤X n ω)
    (w d:ℕ→ℝ)(wp:∀ᶠ n in atTop,0≤w n)(dp:∀ᶠ n in atTop,0<d n)
    (H:Tendsto (fun n=>w n^3*(stageDefect (integralStage (P n) (X n)) (d n)/d n)) atTop (𝓝 0))
    (ε:ℝ)(ep:0<ε)(e1:ε≤1):
    Tendsto (fun n=>w n^3*(P n).real {ω|ε*d n≤X n ω}) atTop (𝓝 0):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using H.div_const ε)
  · filter_upwards [wp] with n W
    exact mul_nonneg (pow_nonneg W _) ENNReal.toReal_nonneg
  · filter_upwards [wp,dp] with n W D
    have I:=mul_le_mul_of_nonneg_left (stageDefect_probability_bound (P n) (X n) (hx n) (ix n) (px n) (d n) ε D ep e1) (pow_nonneg W 3)
    convert I using 1 <;> ring

#print axioms stageDefect_eq_truncated_mean
#print axioms stageDefect_probability_bound
#print axioms rare_spike_probability_limit
end
end HeterogeneousSure
end OrderValue
