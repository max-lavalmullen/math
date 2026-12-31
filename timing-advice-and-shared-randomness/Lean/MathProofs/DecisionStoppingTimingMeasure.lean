import MathProofs.DecisionStoppingDefectMeasureDensity
import MathProofs.DecisionStoppingTimingHorizonVector
namespace DecisionStoppingTiming.Measure
open MeasureTheory Filter Finset
open scoped MeasureTheory
noncomputable section
variable {Ω:Type*} {m₀:MeasurableSpace Ω} {μ:Measure Ω} [IsProbabilityMeasure μ]
open DecisionStoppingDefect.MeasureDensity DecisionStoppingTiming.Horizon

def hit (μ:@Measure Ω m₀) (w Z:ℕ→Ω→ℝ) (i:ℕ):ℝ:=∫ x,w i x*Z i x ∂μ
def prob (μ:@Measure Ω m₀) (w:ℕ→Ω→ℝ) (i:ℕ):ℝ:=∫ x,w i x ∂μ

/-- Adapted thinning of a submartingale preserves the expectation inequality,
without assuming countable generation or regular conditional probabilities. -/
theorem weighted_submartingale (F:Filtration ℕ m₀) (Z:ℕ→Ω→ℝ)
    (S:Submartingale Z F μ) (ZB:∀ i,∀ᵐ x ∂μ,0≤Z i x ∧ Z i x≤1)
    (w:Ω→ℝ) (I:Integrable w μ) (WB:∀ᵐ x ∂μ,0≤w x ∧ w x≤1)
    (i j:ℕ) (L:i≤j) (A:StronglyMeasurable[F i] w):
    (∫ x,w x*Z i x ∂μ)≤∫ x,w x*Z j x ∂μ:=by
  have C:=S.ae_le_condExp L
  have B:=condExp_unit (F i) (F.le i) (Z j) (S.integrable j) (ZB j)
  calc
    _ ≤ ∫ x,w x*(μ[Z j|F i]) x ∂μ := by
      apply integral_mono_ae (unit_mul_integrable _ _ I (S.integrable i) WB (ZB i))
        (unit_mul_integrable _ _ I integrable_condExp WB B)
      filter_upwards [WB,C] with x a h
      exact mul_le_mul_of_nonneg_left h a.1
    _ = ∫ x,(μ[w|F i]) x*Z j x ∂μ :=
      bounded_projection_pair (F i) (F.le i) w (Z j) I (S.integrable j) WB (ZB j)
    _ = _ := by
      rw [condExp_of_stronglyMeasurable (F.le i) A I]

theorem hit_bounds (Z w:ℕ→Ω→ℝ) (ZI:∀ k,Integrable (Z k) μ) (WI:∀ k,Integrable (w k) μ)
    (ZB:∀ k,∀ᵐ x ∂μ,0≤Z k x ∧ Z k x≤1) (WB:∀ k,∀ᵐ x ∂μ,0≤w k x ∧ w k x≤1)
    (k:ℕ):0≤hit μ w Z k ∧ hit μ w Z k≤prob μ w k:=by
  unfold hit prob
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [WB k,ZB k] with x hw z
    exact mul_nonneg hw.1 z.1
  · apply integral_mono_ae (unit_mul_integrable _ _ (WI k) (ZI k) (WB k) (ZB k)) (WI k)
    filter_upwards [WB k,ZB k] with x hw z
    exact mul_le_of_le_one_right hw.1 z.2

/-- Cumulative stopped mass is dominated by the current submartingale mean
for all randomized adapted allocations. The hypothesis permits total mass
less than one at intermediate times. -/
theorem cumulative_submartingale_transport (F:Filtration ℕ m₀) (Z w:ℕ→Ω→ℝ)
    (S:Submartingale Z F μ) (ZB:∀ k,∀ᵐ x ∂μ,0≤Z k x ∧ Z k x≤1)
    (WI:∀ k,Integrable (w k) μ) (WB:∀ k,∀ᵐ x ∂μ,0≤w k x ∧ w k x≤1)
    (WA:∀ k,StronglyMeasurable[F k] (w k))
    (WS:∀ k,∀ᵐ x ∂μ,(∑ i ∈ range (k+1),w i x)≤1) (k:ℕ):
    partialMass (hit μ w Z) k≤∫ x,Z k x ∂μ:=by
  unfold partialMass hit
  calc
    _ ≤ ∑ i ∈ range (k+1),∫ x,w i x*Z k x ∂μ :=
      sum_le_sum fun i I=>weighted_submartingale F Z S ZB (w i) (WI i) (WB i)
        i k (Nat.lt_succ_iff.mp (mem_range.mp I)) (WA i)
    _ = ∫ x,∑ i ∈ range (k+1),w i x*Z k x ∂μ :=
      (integral_finset_sum _ (fun i _=>unit_mul_integrable _ _ (WI i) (S.integrable k) (WB i) (ZB k))).symm
    _ ≤ _ := by
      apply integral_mono_ae (integrable_finset_sum _ (fun i _=>
        unit_mul_integrable _ _ (WI i) (S.integrable k) (WB i) (ZB k))) (S.integrable k)
      filter_upwards [WS k,ZB k] with x hw z
      change (∑ i ∈ range (k+1),w i x*Z k x)≤Z k x
      rw [←sum_mul]
      exact mul_le_of_le_one_left z.1 hw

/-- The sequence theorem applies to the actual expected payoff of any
bounded submartingale on any probability space and adapted allocation. -/
theorem measure_cost_vector_upper (F:Filtration ℕ m₀) (Z w:ℕ→Ω→ℝ)
    (S:Submartingale Z F μ) (ZB:∀ k,∀ᵐ x ∂μ,0≤Z k x ∧ Z k x≤1)
    (WI:∀ k,Integrable (w k) μ) (WB:∀ k,∀ᵐ x ∂μ,0≤w k x ∧ w k x≤1)
    (WA:∀ k,StronglyMeasurable[F k] (w k))
    (WS:∀ k,∀ᵐ x ∂μ,(∑ i ∈ range (k+1),w i x)≤1)
    (n:ℕ) (d:ℕ→ℝ) (D:∀ k,0≤d k) (D0:d 0=0) (DM:∀ k,d k≤d (k+1)) (b:ℝ)
    (B:∀ k,(∫ x,Z k x ∂μ)≤b+d k):
    (∫ x,∑ i ∈ range (n+1),w i x*(Z i x-d i) ∂μ)-b≤costVectorBound d n:=by
  have U:=cost_vector_upper n (hit μ w Z) (prob μ w) d b
    (hit_bounds Z w S.integrable WI ZB WB) D D0 DM
    (fun k=>(cumulative_submartingale_transport F Z w S ZB WI WB WA WS k).trans (B k))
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

#print axioms weighted_submartingale
#print axioms cumulative_submartingale_transport
#print axioms measure_cost_vector_upper
end
end DecisionStoppingTiming.Measure
