import MathProofs.DecisionStoppingTimingMeasureStopping
import MathProofs.DecisionStoppingTimingMeanProfile
namespace DecisionStoppingTiming.Measure
open MeasureTheory Filter Finset
open scoped MeasureTheory
noncomputable section
variable {Ω:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]
open DecisionStoppingDefect.MeasureDensity DecisionStoppingTiming.Horizon
theorem measure_mean_profile_upper (F:Filtration ℕ m₀) (Z w:ℕ→Ω→ℝ)
    (S:Submartingale Z F μ) (ZB:∀ k,∀ᵐ x ∂μ,0≤Z k x ∧ Z k x≤1)
    (WI:∀ k,Integrable (w k) μ) (WB:∀ k,∀ᵐ x ∂μ,0≤w k x ∧ w k x≤1)
    (WA:∀ k,StronglyMeasurable[F k] (w k))
    (WS:∀ k,∀ᵐ x ∂μ,(∑ i ∈ range (k+1),w i x)≤1)
    (n:ℕ) (d:ℕ→ℝ) (D:∀ k,0≤d k) (DM:∀ k,d k≤d (k+1)):
    (∫ x,∑ i ∈ range (n+1),w i x*(Z i x-d i) ∂μ) ≤ meanProfileBound (fun k=>∫ x,Z k x ∂μ) d n:=by
  have C:∀ k,partialMass (hit μ w Z) k≤∫ x,Z k x ∂μ:=
    cumulative_submartingale_transport F Z w S ZB WI WB WA WS
  have U:=mean_profile_upper (hit μ w Z) (prob μ w) (fun k=>∫ x,Z k x ∂μ) d n
    (hit_bounds Z w S.integrable WI ZB WB) C D DM
  have I (i:ℕ):Integrable (fun x=>w i x*(Z i x-d i)) μ:=by
    have A:=unit_mul_integrable _ _ (WI i) (S.integrable i) (WB i) (ZB i)
    have E:Integrable (fun x=>w i x*d i) μ:=(WI i).mul_const _
    convert A.sub E using 1
    ext x;simp [Pi.sub_apply,Pi.mul_apply];ring
  rw [integral_finset_sum _ (fun i _=>I i)]
  have E (i:ℕ):(∫ x,w i x*(Z i x-d i) ∂μ)=hit μ w Z i-d i*prob μ w i:=by
    simp_rw [mul_sub]
    have A:Integrable (fun x=>w i x*Z i x) μ:=unit_mul_integrable _ _ (WI i) (S.integrable i) (WB i) (ZB i)
    have C:Integrable (fun x=>w i x*d i) μ:=(WI i).mul_const _
    rw [integral_sub A C,integral_mul_const]
    unfold hit prob
    ring
  simp_rw [E]
  rw [sum_sub_distrib]
  exact U


theorem measure_stopping_mean_profile_upper (F:Filtration ℕ m₀) (Z:ℕ→Ω→ℝ)
    (S:Submartingale Z F μ) (ZB:∀ k,∀ᵐ x ∂μ,0≤Z k x ∧ Z k x≤1)
    (τ:Ω→ℕ) (ST:IsStoppingTime F τ) (n:ℕ) (T:∀ x,τ x≤n)
    (d:ℕ→ℝ) (D:∀ k,0≤d k) (DM:∀ k,d k≤d (k+1)):
    (∫ x,Z (τ x) x-d (τ x) ∂μ) ≤ meanProfileBound (fun k=>∫ x,Z k x ∂μ) d n:=by
  have U:=measure_mean_profile_upper F Z (stoppingWeight τ) S ZB
    (stoppingWeight_integrable F τ ST) (stoppingWeight_bounds τ)
    (stoppingWeight_adapted F τ ST)
    (fun k=>Eventually.of_forall fun x=>by rw [stoppingWeight_prefix];split_ifs <;> norm_num)
    n d D DM
  rw [show (∫ x,∑ i ∈ range (n+1),stoppingWeight τ i x*(Z i x-d i) ∂μ)=
      ∫ x,Z (τ x) x-d (τ x) ∂μ from integral_congr_ae (Eventually.of_forall (stoppingWeight_payoff τ Z d n T))] at U
  exact U
#print axioms measure_mean_profile_upper
#print axioms measure_stopping_mean_profile_upper
end
end DecisionStoppingTiming.Measure
