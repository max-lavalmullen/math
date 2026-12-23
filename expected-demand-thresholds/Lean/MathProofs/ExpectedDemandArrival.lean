import MathProofs.ExpectedDemandStochastic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Prod

/-! Link between conditional averaging and the independent uniform arrival law. -/
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ExpectedDemand
noncomputable section

local instance (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
  ⟨fun _ => trivial⟩

def uniformArrival (n : ℕ) : Measure (Equiv.Perm (Fin n)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (uniformArrival n) := by
  unfold uniformArrival
  infer_instance

theorem integral_uniformArrival {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    (∫ σ, f σ ∂uniformArrival n) =
      (∑ σ, f σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  have htime (σ : Equiv.Perm (Fin n)) :
      (uniformArrival n).real {σ} = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ := by
    rw [uniformArrival,measureReal_def,PMF.toMeasure_uniformOfFintype_apply _
      (measurableSet_singleton σ)]
    simp
  rw [integral_fintype f Integrable.of_finite]
  simp [htime, smul_eq_mul, div_eq_mul_inv, mul_comm, Finset.sum_mul]

/-- Conditional averaging is the exact independent-product expectation whenever
the measurable payoff is integrable. The actual finite model uses orderAverage,
so this lemma makes its relation to that random-order experiment explicit. -/
theorem product_arrival_payoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (Z : Fin n → Ω → ℝ × ℝ) (t η : ℝ) (k : ℕ)
    (hInt : Integrable (fun z : Ω × Equiv.Perm (Fin n) =>
      acceptedValue (realizedQualifiers Z t η z.1) (fun i => (Z i z.1).1) k z.2 / (k : ℝ))
      (μ.prod (uniformArrival n))) :
    (∫ z : Ω × Equiv.Perm (Fin n),
      acceptedValue (realizedQualifiers Z t η z.1) (fun i => (Z i z.1).1) k z.2 / (k : ℝ)
      ∂μ.prod (uniformArrival n)) =
    ∫ ω, orderAverage (realizedQualifiers Z t η ω) (fun i => (Z i ω).1) k / (k : ℝ) ∂μ := by
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  filter_upwards with ω
  rw [integral_div,integral_uniformArrival]
  rfl

local instance (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (Finset (Fin n)) :=
  ⟨fun _ => trivial⟩

private theorem measurable_realizedQualifiers {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Z : Fin n → Ω → ℝ × ℝ) (hZ : ∀ i, Measurable (Z i)) (t η : ℝ) :
    Measurable (realizedQualifiers Z t η) := by
  classical
  apply measurable_to_countable'
  intro S
  have he : realizedQualifiers Z t η ⁻¹' {S} =
      ⋂ i : Fin n, if i ∈ S then {ω | qualifies t η (Z i ω)}
        else {ω | qualifies t η (Z i ω)}ᶜ := by
    ext ω
    simp only [mem_preimage,mem_singleton_iff,mem_iInter]
    constructor
    · intro h i
      have hv : i ∈ realizedQualifiers Z t η ω ↔ i ∈ S := by rw [h]
      have hh : i ∈ realizedQualifiers Z t η ω ↔ qualifies t η (Z i ω) := by
        simp [realizedQualifiers]
      by_cases hs : i ∈ S <;> simp [hs,← hh,hv]
    · intro h
      ext i
      have hh := h i
      by_cases hs : i ∈ S <;> simpa [hs,realizedQualifiers] using hh
  rw [he]
  apply MeasurableSet.iInter
  intro i
  split
  · exact hZ i (measurable_qualifies t η)
  · exact (hZ i (measurable_qualifies t η)).compl

def acceptedOn {n : ℕ} (i : Fin n) (k : ℕ)
    (p : Finset (Fin n) × Equiv.Perm (Fin n)) : Prop :=
  ∃ hi : i ∈ p.1, qualifierRank p.1 p.2 ⟨i,hi⟩ ∈ firstPositions p.1.card k

private theorem acceptedValue_as_sum {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ)
    (k : ℕ) (σ : Equiv.Perm (Fin n)) :
    acceptedValue S x k σ =
      ∑ i : Fin n, {p | acceptedOn i k p}.indicator (fun _ => x i) (S,σ) := by
  classical
  unfold acceptedValue
  rw [← Finset.sum_filter]
  let g : Fin n → ℝ := fun i =>
    {p | acceptedOn i k p}.indicator (fun _ => x i) (S,σ)
  have hsum : ∑ i ∈ S, g i = ∑ i : Fin n, g i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [g,Set.indicator,acceptedOn,hi]
  rw [← hsum,← Finset.sum_coe_sort S,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [g,Set.indicator,acceptedOn,i.property]

/-- The actual payoff is integrable in the uniform arrival product experiment;
no latent boundedness assumptions on the market values are needed. -/
theorem product_arrival_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (Z : Fin n → Ω → ℝ × ℝ)
    (hZ : ∀ i,Measurable (Z i)) (hX : ∀ i,Integrable (fun ω => (Z i ω).1) μ)
    (t η : ℝ) (k : ℕ) :
    Integrable (fun z : Ω × Equiv.Perm (Fin n) =>
      acceptedValue (realizedQualifiers Z t η z.1) (fun i => (Z i z.1).1) k z.2 / (k : ℝ))
      (μ.prod (uniformArrival n)) := by
  classical
  apply Integrable.div_const
  simp_rw [acceptedValue_as_sum]
  apply integrable_finset_sum
  intro i _
  let S : Set (Ω × Equiv.Perm (Fin n)) :=
    {z | acceptedOn i k (realizedQualifiers Z t η z.1,z.2)}
  have hS : MeasurableSet S := by
    have hmap : Measurable (fun z : Ω × Equiv.Perm (Fin n) =>
        (realizedQualifiers Z t η z.1,z.2)) :=
      ((measurable_realizedQualifiers Z hZ t η).comp measurable_fst).prodMk measurable_snd
    have hfin : MeasurableSet {p : Finset (Fin n) × Equiv.Perm (Fin n) | acceptedOn i k p} :=
      (Set.toFinite _).measurableSet
    exact hmap hfin
  have hXi : Integrable (fun z : Ω × Equiv.Perm (Fin n) => (Z i z.1).1)
      (μ.prod (uniformArrival n)) :=
    (measurePreserving_fst.integrable_comp (hX i).1).2 (hX i)
  have hsi := hXi.indicator hS
  exact hsi

#print axioms product_arrival_integrable
#print axioms integral_uniformArrival
#print axioms product_arrival_payoff
end
end ExpectedDemand
