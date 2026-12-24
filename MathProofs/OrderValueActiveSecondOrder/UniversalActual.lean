import MathProofs.OrderValueActiveSecondOrder.ActualUpper
import MathProofs.OrderValueActiveSecondOrder.UpperLimit
namespace OrderValue
namespace HeterogeneousSure
open Finset MeasureTheory
noncomputable section
universe u

/-- Uniform asymptotic lower bound on the deficit, simultaneously for
all single-random-offer panels with any integrable nonnegative law. The
threshold does not depend on the probability space or sure values. -/
theorem universal_actual_second_order (η:ℝ)(ηp:0<η):
    ∃ T:ℝ,1≤T ∧ ∀ (Ω:Type u) [MeasurableSpace Ω] (P:Measure Ω) [IsProbabilityMeasure P]
      (X:Ω→ℝ)(hx:Measurable X)(ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
      (n:ℕ)(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
      (bounds:∀ i,i≠x→(c i:ℝ)≤(c b:ℝ)),
      let F:=integralStage P X
      let B:ℝ:=c b
      let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
      let m:ℝ:=(activeSet F B c U).card
      let G:=oneRandomStages F c x
      ∀ z:ℝ,T≤z → z^2=m → (activeSet F B c U).Nonempty → 0<revealedOrder G →
        2*Real.sqrt (2/5)/5-η≤z*(2/5-m*(1-hiddenOrder G/revealedOrder G)):=by
  obtain ⟨a,ha,T,hT,J⟩:=universal_second_order_accuracy η ηp
  refine ⟨T,hT,?_⟩
  intro Ω _ P _ X hx ix px n c x b bx bounds
  dsimp only
  intro z hz mz hne Rpos
  let F:=integralStage P X
  let U:=((Finset.univ:Finset (Fin n)).erase x).erase b
  let m:ℝ:=(activeSet F (c b:ℝ) c U).card
  let G:=oneRandomStages F c x
  have zp:0≤z:=by linarith
  have Q:=actual_integrable_second_order P X hx ix px c x b bx bounds z a (Real.sqrt (2/5)) zp mz ha (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by norm_num)]) hne Rpos
  have V:=mul_le_mul_of_nonneg_left Q zp
  have K:=J z hz
  rw [mz] at K
  exact K.trans V

#print axioms universal_actual_second_order
end
end HeterogeneousSure
end OrderValue
