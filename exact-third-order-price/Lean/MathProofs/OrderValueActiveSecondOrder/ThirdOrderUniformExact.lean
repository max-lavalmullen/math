import MathProofs.OrderValueActiveSecondOrder.ThirdOrderActualExact
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

/-- An actual panel on a fixed measurable space. The measure and
random-variable law may vary arbitrarily from panel to panel. -/
structure ThirdOrderActualPanel (Ω:Type*)[MeasurableSpace Ω] where
  P : Measure Ω
  prob : IsProbabilityMeasure P
  X : Ω → ℝ
  hx : Measurable X
  ix : Integrable X P
  px : ∀ᵐ a ∂P,0 ≤ X a
  n : ℕ
  v : Fin n → NNReal
  x : Fin n
  b : Fin n
  bx : b≠x
  bounds : ∀ i,i≠x → (v i:ℝ) ≤ (v b:ℝ)

def ThirdOrderActualPanel.activeCount {Ω:Type*}[MeasurableSpace Ω](Q:ThirdOrderActualPanel Ω):ℕ:=
  (activeSet (integralStage Q.P Q.X) (Q.v Q.b) Q.v (((Finset.univ:Finset (Fin Q.n)).erase Q.x).erase Q.b)).card

def ThirdOrderActualPanel.hiddenValue {Ω:Type*}[MeasurableSpace Ω](Q:ThirdOrderActualPanel Ω):ℝ:=
  hiddenOrder (oneRandomStages (integralStage Q.P Q.X) Q.v Q.x)

def ThirdOrderActualPanel.revealedValue {Ω:Type*}[MeasurableSpace Ω](Q:ThirdOrderActualPanel Ω):ℝ:=
  revealedOrder (oneRandomStages (integralStage Q.P Q.X) Q.v Q.x)

def ThirdOrderActualPanel.correction {Ω:Type*}[MeasurableSpace Ω](Q:ThirdOrderActualPanel Ω)(w:ℝ):ℝ:=
  w*(w^2*(2/5-(Q.activeCount:ℝ)*(1-Q.hiddenValue/Q.revealedValue))-2*Real.sqrt (2/5)/5)

/-- Uniform lower threshold, rather than only a bound on second-order
sharp families, for arbitrary actual laws on the given measurable space.
The space of nonnegative laws on the real line is a special case. -/
theorem actual_exact_uniform_threshold {Ω:Type*}[MeasurableSpace Ω]
    (c:ℝ)(hc:c<4/(5*Real.sqrt (Real.sqrt (2/5)))) :
    ∃ W:ℝ,∀ (Q:ThirdOrderActualPanel Ω)(w:ℝ), W ≤ w → w^4=(Q.activeCount:ℝ) →
      Q.activeCount>0 → 0<Q.revealedValue → c ≤ Q.correction w:=by
  by_contra! h
  have H (j:ℕ):∃ Q:ThirdOrderActualPanel Ω,∃ w:ℝ,(j:ℝ) ≤ w ∧
      w^4=(Q.activeCount:ℝ) ∧ Q.activeCount>0 ∧ 0<Q.revealedValue ∧ Q.correction w<c:=by
    obtain ⟨Q,w,hw,hm,hA,hR,H⟩:=h (j:ℝ)
    exact ⟨Q,w,hw,hm,hA,hR,H⟩
  choose Q w hw hm hA hR hC using H
  have hwT:Tendsto w atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop b)] with n H
    exact H.trans (hw n)
  letI : ∀ n,IsProbabilityMeasure (Q n).P:=fun n=>(Q n).prob
  let β:=Real.sqrt (2/5)
  have bp:0<β:=Real.sqrt_pos.2 (by norm_num)
  have b2:β^2=2/5:=Real.sq_sqrt (by norm_num)
  have b1:β<1:=by by_contra! J; nlinarith only [b2, mul_nonneg (sub_nonneg.mpr J) (show 0 ≤ β+1 by positivity)]
  have l:=actual_integrable_exact_unconditional_lower (Ω:=fun _=>Ω)
    (fun n=>(Q n).P) (fun n=>(Q n).X)
    (fun n=>(Q n).hx) (fun n=>(Q n).ix) (fun n=>(Q n).px)
    (fun n=>(Q n).n) (fun n=>(Q n).v) (fun n=>(Q n).x) (fun n=>(Q n).b)
    (fun n=>(Q n).bx) (fun n=>(Q n).bounds)
    (fun n=>w n^2) w β 1 c bp b2 (by norm_num) (by linarith) hwT
    (Eventually.of_forall (fun n=>rfl)) (Eventually.of_forall (fun n=>⟨by
      change (w n^2)^2=((Q n).activeCount:ℝ)
      rw [←hm n];ring,card_pos.mp (hA n),hR n⟩)) hc
  have E:∀ᶠ n in atTop,c ≤ (Q n).correction (w n):=l
  have F:∀ᶠ n in atTop,False:=E.mono (fun n H=>not_lt_of_ge H (hC n))
  exact F.exists.elim (fun n H=>H)

#print axioms actual_exact_uniform_threshold
end
end HeterogeneousSure
end OrderValue
