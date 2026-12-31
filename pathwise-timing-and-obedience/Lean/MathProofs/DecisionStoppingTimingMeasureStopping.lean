import MathProofs.DecisionStoppingTimingMeasure
import MathProofs.DecisionStoppingTimingFixedBaseline
namespace DecisionStoppingTiming.Measure
open MeasureTheory Filter Finset
open scoped MeasureTheory
noncomputable section
variable {Ω:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]
open DecisionStoppingDefect.MeasureDensity DecisionStoppingTiming.Horizon

def stoppingWeight (τ:Ω→ℕ) (k:ℕ) (x:Ω):ℝ := if τ x=k then 1 else 0

theorem stoppingWeight_adapted (F:Filtration ℕ m₀) (τ:Ω→ℕ) (S:IsStoppingTime F τ) (k:ℕ):
    StronglyMeasurable[F k] (stoppingWeight τ k):=by
  have A:MeasurableSet[F k] {x|τ x=k}:=S.measurableSet_eq k
  have E:stoppingWeight τ k=Set.indicator {x|τ x=k} (fun _=> (1:ℝ)):=by
    funext x
    by_cases H:τ x=k <;> simp [stoppingWeight,H]
  rw [E]
  exact (stronglyMeasurable_const (b:=(1:ℝ))).indicator A

theorem stoppingWeight_integrable (F:Filtration ℕ m₀) (τ:Ω→ℕ) (S:IsStoppingTime F τ) (k:ℕ):
    Integrable (stoppingWeight τ k) μ:=by
  apply Integrable.of_bound (((stoppingWeight_adapted F τ S k).mono (F.le k)).aestronglyMeasurable) 1
  exact Eventually.of_forall fun x=>by unfold stoppingWeight;split_ifs <;> norm_num

theorem stoppingWeight_bounds (τ:Ω→ℕ) (k:ℕ):
    ∀ᵐ x ∂μ,0≤stoppingWeight τ k x ∧ stoppingWeight τ k x≤1:=by
  exact Eventually.of_forall fun x=>by unfold stoppingWeight;split_ifs <;> norm_num

theorem stoppingWeight_prefix (τ:Ω→ℕ) (k:ℕ) (x:Ω):
    (∑ i ∈ range (k+1),stoppingWeight τ i x)=(if τ x≤k then 1 else 0):=by
  unfold stoppingWeight
  rw [sum_ite_eq (range (k+1)) (τ x)]
  simp [mem_range,Nat.lt_succ_iff]

theorem stoppingWeight_payoff (τ:Ω→ℕ) (Z:ℕ→Ω→ℝ) (d:ℕ→ℝ) (n:ℕ)
    (T:∀ x,τ x≤n) (x:Ω):
    (∑ i ∈ range (n+1),stoppingWeight τ i x*(Z i x-d i))=Z (τ x) x-d (τ x):=by
  unfold stoppingWeight
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq]
  simp [mem_range,Nat.lt_succ_of_le (T x)]

/-- Actual stopping time version on arbitrary probability spaces. -/
theorem measure_stopping_cost_bound (F:Filtration ℕ m₀) (Z:ℕ→Ω→ℝ)
    (S:Submartingale Z F μ) (ZB:∀ k,∀ᵐ x ∂μ,0≤Z k x ∧ Z k x≤1)
    (τ:Ω→ℕ) (ST:IsStoppingTime F τ) (n:ℕ) (T:∀ x,τ x≤n)
    (d:ℕ→ℝ) (D:∀ k,0≤d k) (D0:d 0=0) (DM:∀ k,d k≤d (k+1)) (b:ℝ)
    (B:∀ k,(∫ x,Z k x ∂μ)≤b+d k):
    (∫ x,Z (τ x) x-d (τ x) ∂μ)-b≤costVectorBound d n:=by
  have U:=measure_cost_vector_upper F Z (stoppingWeight τ) S ZB
    (stoppingWeight_integrable F τ ST) (stoppingWeight_bounds τ)
    (stoppingWeight_adapted F τ ST)
    (fun k=>Eventually.of_forall fun x=>by rw [stoppingWeight_prefix];split_ifs <;> norm_num)
    n d D D0 DM b B
  rw [show (∫ x,∑ i ∈ range (n+1),stoppingWeight τ i x*(Z i x-d i) ∂μ)=
      ∫ x,Z (τ x) x-d (τ x) ∂μ from integral_congr_ae (Eventually.of_forall (stoppingWeight_payoff τ Z d n T))] at U
  exact U

theorem measure_fixed_baseline_upper (F:Filtration ℕ m₀) (Z w:ℕ→Ω→ℝ)
    (S:Submartingale Z F μ) (ZB:∀ k,∀ᵐ x ∂μ,0≤Z k x ∧ Z k x≤1)
    (WI:∀ k,Integrable (w k) μ) (WB:∀ k,∀ᵐ x ∂μ,0≤w k x ∧ w k x≤1)
    (WA:∀ k,StronglyMeasurable[F k] (w k))
    (WS:∀ k,∀ᵐ x ∂μ,(∑ i ∈ range (k+1),w i x)≤1)
    (n:ℕ) (d:ℕ→ℝ) (D:∀ k,0≤d k) (D0:d 0=0) (DM:∀ k,d k≤d (k+1)) (b:ℝ)
    (B:∀ k,(∫ x,Z k x ∂μ)≤b+d k) (BC:0≤b ∧ b≤1):
    (∫ x,∑ i ∈ range (n+1),w i x*(Z i x-d i) ∂μ)-b≤fixedBaselineBound d b n:=by
  have C:∀ k,partialMass (hit μ w Z) k≤∫ x,Z k x ∂μ:=
    cumulative_submartingale_transport F Z w S ZB WI WB WA WS
  have U:=fixed_baseline_cost_vector_upper n (hit μ w Z) (prob μ w) d b
    (hit_bounds Z w S.integrable WI ZB WB) D D0 DM
    (fun k=>(C k).trans (B k))
    (fun k=>(C k).trans (by
      have A: (∫ x,Z k x ∂μ)≤∫ _x:Ω,(1:ℝ) ∂μ:=
        integral_mono_ae (S.integrable k) (integrable_const _) ((ZB k).mono fun x H=>H.2)
      simpa using A)) BC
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

#print axioms stoppingWeight_adapted
#print axioms measure_stopping_cost_bound
#print axioms measure_fixed_baseline_upper
end
end DecisionStoppingTiming.Measure
