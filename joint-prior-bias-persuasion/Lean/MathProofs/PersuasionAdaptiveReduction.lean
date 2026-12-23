import MathProofs.JointPriorBiasPersuasion
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Transfer from fully randomized history protocols to the state-history
choice rule in the compact-family lower bound. The evolving private history
is an arbitrary measurable space, which can include preselected policy
randomness, observed signals, responses, and the next chosen scheme. -/
namespace JointPriorBiasPersuasion
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

private theorem x₂_le_one (x : Occupancy) : x.x₂ ≤ 1 := by
  linarith [x.receiver_constraint, x.first_le, x.third_nonneg]

private theorem x₃_le_one (x : Occupancy) : x.x₃ ≤ 1 := by
  linarith [x.receiver_constraint, x.first_le, x.second_nonneg]

section Mean

variable {α : Type*} [MeasurableSpace α]

private theorem bounded_integrable {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ a, ‖f a‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall h)

private theorem coord_integrable (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → Occupancy) (h1 : Measurable fun a => (f a).x₁)
    (h2 : Measurable fun a => (f a).x₂) (h3 : Measurable fun a => (f a).x₃) :
    (Integrable (fun a => (f a).x₁) μ) ∧
      (Integrable (fun a => (f a).x₂) μ) ∧ (Integrable (fun a => (f a).x₃) μ) := by
  refine ⟨bounded_integrable h1 (C := 1) ?_,bounded_integrable h2 (C := 1) ?_,bounded_integrable h3 (C := 1) ?_⟩
  · intro a; rw [Real.norm_of_nonneg (f a).first_nonneg]; exact (f a).first_le
  · intro a; rw [Real.norm_of_nonneg (f a).second_nonneg]; exact x₂_le_one (f a)
  · intro a; rw [Real.norm_of_nonneg (f a).third_nonneg]; exact x₃_le_one (f a)

def averageOccupancy (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → Occupancy) (h1 : Measurable fun a => (f a).x₁)
    (h2 : Measurable fun a => (f a).x₂) (h3 : Measurable fun a => (f a).x₃) :
    Occupancy := by
  have H := coord_integrable μ f h1 h2 h3
  have i1 := H.1
  have i2 := H.2.1
  have i3 := H.2.2
  refine ⟨∫ a, (f a).x₁ ∂μ, ∫ a, (f a).x₂ ∂μ, ∫ a, (f a).x₃ ∂μ,
    integral_nonneg (fun a => (f a).first_nonneg),
    integral_nonneg (fun a => (f a).second_nonneg),
    integral_nonneg (fun a => (f a).third_nonneg), ?_, ?_⟩
  · simpa using integral_mono i1 (integrable_const (1:ℝ)) (fun a => (f a).first_le)
  · have H := integral_mono ((i2.const_mul (4:ℝ)).add (i3.const_mul (4:ℝ))) i1
      (fun a => (f a).receiver_constraint)
    change (∫ a, (4:ℝ)*(f a).x₂ + 4*(f a).x₃ ∂μ) ≤ _ at H
    rw [integral_add (i2.const_mul (4:ℝ)) (i3.const_mul (4:ℝ)),integral_const_mul,integral_const_mul] at H
    exact H

private theorem payoff_integrable (μ : Measure α) [IsFiniteMeasure μ] (b : ℝ)
    (f : α → Occupancy) (h1 : Measurable fun a => (f a).x₁)
    (h2 : Measurable fun a => (f a).x₂) (h3 : Measurable fun a => (f a).x₃) :
    Integrable (fun a => payoff b (f a)) μ := by
  obtain ⟨i1,i2,i3⟩ := coord_integrable μ f h1 h2 h3
  exact ((i1.const_mul _).add (i2.const_mul _)).add (i3.const_mul _)

theorem integral_payoff_eq_average (μ : Measure α) [IsProbabilityMeasure μ] (b : ℝ)
    (f : α → Occupancy) (h1 : Measurable fun a => (f a).x₁)
    (h2 : Measurable fun a => (f a).x₂) (h3 : Measurable fun a => (f a).x₃) :
    ∫ a, payoff b (f a) ∂μ = payoff b (averageOccupancy μ f h1 h2 h3) := by
  obtain ⟨i1,i2,i3⟩ := coord_integrable μ f h1 h2 h3
  unfold payoff averageOccupancy
  have j1 := i1.const_mul (μ₁ b/3)
  have j2 := i2.const_mul ((2/3)*μ₂ b)
  have j3 := i3.const_mul (μ₃ b)
  have j12 : Integrable (fun a => μ₁ b / 3 * (f a).x₁ + (2/3)*μ₂ b*(f a).x₂) μ := j1.add j2
  rw [integral_add j12 j3, integral_add j1 j2]
  simp only [integral_const_mul]

end Mean

section Protocol

variable (X : ℕ → Type*) [∀ n, MeasurableSpace (X n)]

structure AdaptiveProtocol where
  initial : Measure (X 0)
  initialProb : IsProbabilityMeasure initial
  step : (n : ℕ) → Fin 3 → Kernel (X n) (X (n+1))
  stepMarkov : ∀ n i, IsMarkovKernel (step n i)
  use : (n : ℕ) → X n → Occupancy
  meas₁ : ∀ n, Measurable fun a => (use n a).x₁
  meas₂ : ∀ n, Measurable fun a => (use n a).x₂
  meas₃ : ∀ n, Measurable fun a => (use n a).x₃

namespace AdaptiveProtocol

variable {X} (K : AdaptiveProtocol X)

/-- Conditional law of the full private history given the precise observed
state prefix. Its construction does not involve the hidden parameter. -/
def conditional : (n : ℕ) → History n → Measure (X n)
  | 0, _ => K.initial
  | n+1, ω => K.step n ω.1 ∘ₘ conditional n ω.2

instance conditional_isProbability (n : ℕ) (ω : History n) :
    IsProbabilityMeasure (K.conditional n ω) := by
  induction n with
  | zero => exact K.initialProb
  | succ n ih =>
    letI := K.stepMarkov n ω.1
    haveI := ih ω.2
    refine ⟨?_⟩
    change (K.step n ω.1 ∘ₘ K.conditional n ω.2) univ = 1
    rw [Measure.comp_apply_univ,measure_univ]

/-- Unconditional law, recursively advancing the actual history with the
fresh-state probabilities and the state-specific history kernel. -/
def law (b : ℝ) : (n : ℕ) → Measure (X n)
  | 0 => K.initial
  | n+1 => ∑ i : Fin 3, ENNReal.ofReal (prior b i) • (K.step n i ∘ₘ law b n)

private theorem comp_finset_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (s : Finset ι) (ν : ι → Measure α) :
    κ ∘ₘ (∑ i ∈ s, ν i) = ∑ i ∈ s, (κ ∘ₘ ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a _ ha ih => simp [Finset.sum_insert ha, ih]

theorem law_state_mixture (b : ℝ) (hb : Admissible b) (n : ℕ) :
    K.law b n = ∑ ω : History n, ENNReal.ofReal (productMass (prior b) n ω) • K.conditional n ω := by
  classical
  induction n with
  | zero =>
    change K.initial = ∑ ω : PUnit, ENNReal.ofReal 1 • K.initial
    simp
  | succ n ih =>
    change (∑ i : Fin 3, ENNReal.ofReal (prior b i) • (K.step n i ∘ₘ K.law b n)) =
      ∑ ω : Fin 3 × History n, ENNReal.ofReal (prior b ω.1 * productMass (prior b) n ω.2) •
        (K.step n ω.1 ∘ₘ K.conditional n ω.2)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih,comp_finset_measure,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Measure.comp_smul,smul_smul,ENNReal.ofReal_mul (le_trans (by norm_num : (0:ℝ) ≤ 1/6) (prior_coordinate_pos hb i).le)]

def averagedRule : ChoiceRule := fun n ω =>
  averageOccupancy (K.conditional n ω) (K.use n) (K.meas₁ n) (K.meas₂ n) (K.meas₃ n)

def regret (b : ℝ) (T : ℕ) : ℝ :=
  ∑ n ∈ Finset.range T, (∫ a, (oracle b - payoff b (K.use n a)) ∂(K.law b n))

theorem adaptive_regret_eq_state_history (b : ℝ) (hb : Admissible b) (T : ℕ) :
    K.regret b T = totalRegret b T K.averagedRule := by
  classical
  unfold regret totalRegret
  apply Finset.sum_congr rfl
  intro n _
  rw [K.law_state_mixture b hb n]
  have hi (ω : History n) :
      Integrable (fun a => oracle b - payoff b (K.use n a))
        (ENNReal.ofReal (productMass (prior b) n ω) • K.conditional n ω) := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact (integrable_const (oracle b)).sub
      (payoff_integrable (K.conditional n ω) b (K.use n) (K.meas₁ n) (K.meas₂ n) (K.meas₃ n))
  rw [integral_finset_sum_measure (fun ω _ => hi ω)]
  unfold roundRegret
  apply Finset.sum_congr rfl
  intro ω _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (productMass_pos (fun i => lt_trans (by norm_num : (0:ℝ) < 1/6) (prior_coordinate_pos hb i)) n ω).le,
    integral_sub (integrable_const _) (payoff_integrable _ _ _ (K.meas₁ n) (K.meas₂ n) (K.meas₃ n)),
    integral_payoff_eq_average _ _ _ (K.meas₁ n) (K.meas₂ n) (K.meas₃ n)]
  simp [averagedRule,smul_eq_mul]

theorem compact_family_adaptive_lower_bound (T : ℕ) (hT : 0 < T) :
    ∃ b, Admissible b ∧ Real.sqrt (T:ℝ)/40000 ≤ K.regret b T := by
  obtain ⟨b,hb,H⟩ := compact_family_lower_bound T hT K.averagedRule
  exact ⟨b,hb,(K.adaptive_regret_eq_state_history b hb T).symm ▸ H⟩

end AdaptiveProtocol
end Protocol

#print axioms AdaptiveProtocol.law_state_mixture
#print axioms AdaptiveProtocol.adaptive_regret_eq_state_history
#print axioms AdaptiveProtocol.compact_family_adaptive_lower_bound
end
end JointPriorBiasPersuasion
