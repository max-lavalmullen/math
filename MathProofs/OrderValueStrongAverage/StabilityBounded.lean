import MathProofs.OrderValueStrongAverage.StabilityNormalized
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory StrongAverage
noncomputable section
set_option maxHeartbeats 0

/-- Bounded payoff expectation estimate from one tail probability. -/
theorem bounded_mean_tail {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](Y:Ω→ℝ)(hy:Measurable Y)(iy:Integrable Y P)
    (M t:ℝ)(hM:0≤M)(ht:0≤t)(cap:∀ᵐ w ∂P,Y w≤M):
    (∫ w,Y w ∂P)≤t+M*P.real {w|t≤Y w}:=by
  let S: Set Ω:={w|t≤Y w}
  have meas:MeasurableSet S:=measurableSet_le measurable_const hy
  let f:Ω→ℝ:=S.indicator (fun _=>M)
  have ifi:Integrable f P:=(integrable_const M).indicator meas
  have K:∀ᵐ w ∂P,Y w≤t+f w:=by
    filter_upwards [cap] with w hw
    by_cases h:w∈S
    · simp [f,Set.indicator_of_mem h];linarith
    · have h':Y w<t:=lt_of_not_ge h
      simp [f,Set.indicator_of_notMem h];linarith
  have H:=integral_mono_ae iy ((integrable_const t).add ifi) K
  change (∫ w,Y w ∂P)≤∫ w,t+f w ∂P at H
  rw [integral_add (integrable_const t) ifi,integral_const,
    show P.real Set.univ=1 by simp [measureReal_def],one_smul] at H
  dsimp [f] at H
  rw [integral_indicator_const M meas,smul_eq_mul] at H
  simpa [S,mul_comm] using H

/-- With a fixed normalized upper cap, every actual panel is separated by an
explicit strictly positive gap from the sharp unrestricted ratio. -/
theorem actual_integrable_42_cap_gap {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x → (c i:ℝ)≤(c b:ℝ))(M:ℝ)(M0:0≤M):
    let F:=integralStage P X
    let B:ℝ:=c b
    let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
    let G:=oneRandomStages F c x
    let R:=revealedOrder G
    let ε:=hiddenOrder G/R-(45406349082953/45745262998392:ℝ)
    (activeSet F B c U).card=42 → 0<R →
    (∀ᵐ w ∂P,X w/R≤M) →
    min ((314028/1537897:ℝ)/651258)
      ((3*(628056/1537897:ℝ)/4)/(217086+9048*M/(628056/1537897:ℝ)))≤ε:=by
  dsimp only
  intro card pos cap
  let F:=integralStage P X
  let G:=oneRandomStages F c x
  let R:=revealedOrder G
  let ε:=hiddenOrder G/R-(45406349082953/45745262998392:ℝ)
  let u:ℝ:=628056/1537897
  change min ((314028/1537897:ℝ)/651258) ((3*u/4)/(217086+9048*M/u))≤ε
  by_cases near:ε≤(314028/1537897:ℝ)/651258
  · have H:=actual_integrable_42_normalized P X hx ix px c x b bx bounds card pos near
    obtain ⟨_,_,_,mean,_,tails⟩:=H
    change |F 0/R-u|≤217086*ε at mean
    have low: u-217086*ε≤F 0/R:=by linarith only [(abs_le.mp mean).1]
    let Y:=fun w=>X w/R
    have my:Measurable Y:=hx.div_const _
    have iy:Integrable Y P:=by
      exact ix.div_const _
    have tpos:0<u/4:=by norm_num [u]
    have K:=bounded_mean_tail P Y my iy M (u/4) M0 tpos.le cap
    have μeq: F 0/R=∫ w,Y w ∂P:=by
      unfold F integralStage Y
      rw [integral_div]
      congr 1
      exact integral_congr_ae (px.mono fun w h=>max_eq_left h)
    rw [←μeq] at K
    have T:=tails (u/4) tpos
    have E:min (314028/1537897:ℝ) (u/4)=u/4:=by norm_num [u]
    rw [E] at T
    change P.real {w|u/4≤Y w}≤2262*ε/(u/4) at T
    have L:=mul_le_mul_of_nonneg_left T M0
    have denom:0<(217086+9048*M/u):=by
      have up:0<u:=by norm_num [u]
      positivity
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ denom).mpr
    have Q:M*(2262*ε/(u/4))=(9048*M/u)*ε:=by ring
    rw [Q] at L
    linarith only [low,K,L]
  · exact (min_le_left _ _).trans (lt_of_not_ge near).le

#print axioms bounded_mean_tail
#print axioms actual_integrable_42_cap_gap
end
end HeterogeneousSure
end OrderValue
