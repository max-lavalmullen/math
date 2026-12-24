import MathProofs.OrderValueStrongAverage.RepeatMaximum
import MathProofs.OrderValueStrongAverage.Actual43
import MathProofs.OrderValueStrongAverage.Actual44
import MathProofs.OrderValueStrongAverage.Actual45
import MathProofs.OrderValueStrongAverage.Actual46
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 0

theorem reentrant_cutoff_max (m k:ℕ)(hm:43≤m)(hm':m≤49)(hk:k≤m):
    loss m k≤loss m 8:=by
  apply cutoff_max_from_neighbors m 8 k (by omega) hk
  · interval_cases m <;> norm_num [slope]
  · interval_cases m <;> norm_num [slope]

theorem repeated_strict_break_again :
    (1-(834036845303/839689400193:ℝ))>loss 47 8 ∧
    (1-(20496304720093/20632711163568:ℝ))>loss 48 8 ∧
    (1-(3541499584811/3564651350015:ℝ))>loss 49 8:=by
  rw [loss_closed _ _ (by decide),loss_closed _ _ (by decide),loss_closed _ _ (by decide)]
  norm_num

theorem repeated_sharp_again {Ω:Type*}[MeasurableSpace Ω]
    (P:Measure Ω)[IsProbabilityMeasure P](X:Ω→ℝ)(hx:Measurable X)
    (ix:Integrable X P)(px:∀ᵐ w ∂P,0≤X w)
    {n:ℕ}(c:Fin n→NNReal)(x b:Fin n)(bx:b≠x)
    (bounds:∀ i,i≠x → (c i:ℝ)≤(c b:ℝ))
    (m:ℕ)(hm:43≤m)(hm':m≤46)
    (active:(activeSet (integralStage P X) (c b:ℝ) c (((univ:Finset (Fin n)).erase x).erase b)).card=m):
    (1-loss m 8)*revealedOrder (oneRandomStages (integralStage P X) c x)≤
      hiddenOrder (oneRandomStages (integralStage P X) c x):=by
  interval_cases m
  · rw [loss_closed _ _ (by decide)]
    norm_num
    have H:=actual_integrable_43_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · rw [loss_closed _ _ (by decide)]
    norm_num
    have H:=actual_integrable_44_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · rw [loss_closed _ _ (by decide)]
    norm_num
    have H:=actual_integrable_45_active P X hx ix px c x b bx bounds active
    linarith only [H]
  · rw [loss_closed _ _ (by decide)]
    norm_num
    have H:=actual_integrable_46_active P X hx ix px c x b bx bounds active
    linarith only [H]

#print axioms reentrant_cutoff_max
#print axioms repeated_strict_break_again
#print axioms repeated_sharp_again
end
end StrongAverage
end HeterogeneousSure
end OrderValue
