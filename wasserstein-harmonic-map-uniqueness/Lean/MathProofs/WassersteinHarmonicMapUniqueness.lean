import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Supporting formalization for partly absolutely continuous Wasserstein harmonic maps

This is an internal, incomplete formalization. It is not a verification of the
paper's main theorem. The definitions and lemmas below can be reused in a
future proof, but do not make any unproved analytic implication an axiom.

Dependency frontier for the actual theorem:

* Build the Euclidean Lipschitz-domain trace theory, then identify its
  metric-ACL trace with the weak boundary-flux trace. Prove the equivalence
  of the kinetic energy below and the metric difference-quotient energy,
  including lower semicontinuity, minimizer existence, and uniqueness of
  the minimal velocity. These are the interfaces from Lavenant (2019).
* For the Gaussian step, identify the convolved flux quotient as a
  conditional expectation, verify the variable-heat-time flux up to time
  zero, capacity of convex projection to preserve admissibility, and the
  logarithmic entropy/action estimate. The projection identity proved here
  does not imply these facts.
* Prove the two Gaussian renormalization distributional identities, global
  summability of the dyadic dissipation, convergence of heat labels to the
  Radon–Nikodym label, and a.e. constancy for functions with weak gradient
  zero on a connected source. The scalar dyadic argument below starts only
  after these estimates, without assuming them globally.
* Establish the confined power-entropy EVI flow, the Sobolev two-point
  flow-interchange inequality, identification of weak harmonic extension
  with the Poisson integral, Dahlberg absolute continuity, and almost
  everywhere nontangential convergence on Lipschitz boundaries.
* Upgrade weak convergence plus power-entropy convergence to total
  variation using dyadic spatial partitions. The Bernoulli affinity gap
  below is one step; convergence of cell averages and the singular parts
  in the full proof have not been formalized.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff BigOperators ENNReal Topology MeasureTheory

namespace WassersteinHarmonicMapUniqueness

/-- Euclidean coordinates; when a squared Euclidean norm is needed we sum the
coordinate squares explicitly (the ordinary function-space norm differs). -/
abbrev Coord (n : ℕ) := Fin n → ℝ

/-- A finite measure supported on the fixed target. -/
def SupportedLaw {q : ℕ} (D : Set (Coord q)) (μ : Measure (Coord q)) : Prop :=
  IsProbabilityMeasure μ ∧ μ Dᶜ = 0

/-- Quadratic Wasserstein squared as the infimum of the quadratic coupling cost. -/
noncomputable def wassersteinSquared {q : ℕ} (μ ν : Measure (Coord q)) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (Coord q × Coord q) //
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν},
    ∫⁻ yz, ENNReal.ofReal (∑ j : Fin q, (yz.1 j - yz.2 j) ^ 2) ∂π.1

/-- Joint phase-space law for the source-volume measure and the target kernel. -/
noncomputable def phaseMeasure {d q : ℕ}
    (Ω : Set (Coord d)) (μ : Kernel (Coord d) (Coord q)) :
    Measure (Coord d × Coord q) :=
  (volume.restrict Ω).compProd μ

/-- Coordinate form of the kinetic action, including the paper's factor 1/2. -/
noncomputable def kineticAction {d q : ℕ}
    (Ω : Set (Coord d)) (μ : Kernel (Coord d) (Coord q))
    (v : Fin d → (Coord d × Coord q) → Coord q) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ z,
    ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin q, (v i z j) ^ 2) ∂phaseMeasure Ω μ

/-- Weak continuity equations on the ambient target, with the kernel already
extended by zero off its support: exactly the no-flux test convention in §1.
Admissibility includes finite kinetic action and joint a.e. measurability. -/
def AdmissibleVelocity {d q : ℕ}
    (Ω : Set (Coord d)) (μ : Kernel (Coord d) (Coord q))
    (v : Fin d → (Coord d × Coord q) → Coord q) : Prop :=
  (∀ i, AEStronglyMeasurable (v i) (phaseMeasure Ω μ)) ∧
  kineticAction Ω μ v < ⊤ ∧
  ∀ (i : Fin d) (ψ : (Coord d × Coord q) → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ Ω ×ˢ univ →
    (∫ z, (fderiv ℝ ψ z) (Pi.single i 1, 0) +
        (fderiv ℝ ψ z) (0, v i z) ∂phaseMeasure Ω μ) = 0

/-- Lavenant's kinetic Dirichlet energy (finite iff an admissible velocity
exists, with `iInf ∅ = ⊤`). -/
noncomputable def dirichletEnergy {d q : ℕ}
    (Ω : Set (Coord d)) (μ : Kernel (Coord d) (Coord q)) : ℝ≥0∞ :=
  ⨅ v : {v : Fin d → (Coord d × Coord q) → Coord q // AdmissibleVelocity Ω μ v},
    kineticAction Ω μ v.1

set_option maxHeartbeats 1000000 in
theorem dirichletEnergy_le_action {d q : ℕ} {Ω : Set (Coord d)}
    {μ : Kernel (Coord d) (Coord q)} {v : Fin d → (Coord d × Coord q) → Coord q}
    (h : AdmissibleVelocity Ω μ v) : dirichletEnergy Ω μ ≤ kineticAction Ω μ v := by
  unfold dirichletEnergy
  exact iInf_le (fun w : {v : Fin d → (Coord d × Coord q) → Coord q //
        AdmissibleVelocity Ω μ v} => kineticAction Ω μ w.1) ⟨v, h⟩

theorem dirichletEnergy_finite_iff {d q : ℕ} {Ω : Set (Coord d)}
    {μ : Kernel (Coord d) (Coord q)} :
    dirichletEnergy Ω μ < ⊤ ↔ ∃ v, AdmissibleVelocity Ω μ v := by
  constructor
  · intro h
    by_contra hn
    letI : IsEmpty {v : Fin d → (Coord d × Coord q) → Coord q //
        AdmissibleVelocity Ω μ v} := ⟨fun v => hn ⟨v.1, v.2⟩⟩
    simp [dirichletEnergy] at h
  · rintro ⟨v, hv⟩
    exact (dirichletEnergy_le_action hv).trans_lt hv.2.1

/-- Boundary surface measure, pulled from the actual Euclidean metric through
the coordinate equivalence. Mathlib's Hausdorff normalization is harmless for
the positivity/null-set condition, not for the unscaled boundary-flux identity. -/
noncomputable def boundarySurface {d : ℕ} (Ω : Set (Coord d)) : Measure (Coord d) :=
  ((Measure.hausdorffMeasure (↑(d - 1) : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))).map (EuclideanSpace.equiv (Fin d) ℝ)).restrict
      (frontier Ω)

/-- The boundary hypothesis of the paper: positive surface measure of
points with absolutely continuous trace laws. -/
def PositiveACTrace {d q : ℕ} (Ω : Set (Coord d)) (g : Kernel (Coord d) (Coord q)) : Prop :=
  0 < boundarySurface Ω {x | (g x).AbsolutelyContinuous volume}

/-- The finite power entropy of §5, with the singular part ignored through
the Lebesgue Radon–Nikodym derivative. -/
noncomputable def powerEntropy {q : ℕ} (β : ℝ) (law : Measure (Coord q)) : ℝ :=
  -(∫ y, ((law.rnDeriv volume y).toReal) ^ β)

/-- The kinetic loss is the squared L² prediction error.  This is the
conditional-expectation calculation in §3, independently of the production
of the conditional expectation as the Gaussian convolution quotient. -/
theorem conditional_kinetic_defect_l2
    {α E : Type*} {m m₀ : MeasurableSpace α} {μ : @Measure α m₀}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hm : m ≤ m₀) (v : Lp E 2 μ) :
    let w : Lp E 2 μ := condExpL2 E ℝ hm v
    ‖v‖ ^ 2 - ‖w‖ ^ 2 = ‖v - w‖ ^ 2 := by
  dsimp only
  let w : Lp E 2 μ := condExpL2 E ℝ hm v
  change ‖v‖ ^ 2 - ‖w‖ ^ 2 = ‖v - w‖ ^ 2
  have hw : AEStronglyMeasurable[m] w μ :=
    aestronglyMeasurable_condExpL2 (𝕜 := ℝ) hm v
  have hh : inner ℝ w w = inner ℝ v w :=
    inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm v w hw
  rw [norm_sub_sq_real, ← hh, real_inner_self_eq_norm_sq]
  ring

/-- The centered moment identity underlying the label argument. -/
theorem label_centered_second_moment
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : α → ℝ} (h₁ : Integrable h μ) (h₂ : Integrable (fun y => h y ^ 2) μ)
    (mean : (∫ y, h y ∂μ) = 1 / 2) :
    (∫ y, (h y - 1 / 2) ^ 2 ∂μ) = (∫ y, h y ^ 2 ∂μ) - 1 / 4 := by
  have hConst : Integrable (fun _ : α => (1 / 4 : ℝ)) μ := integrable_const _
  have hCentered :
      (fun y => (h y - 1 / 2) ^ 2) = (fun y => h y ^ 2 - h y + (1 / 4 : ℝ)) := by
    funext y
    ring
  rw [hCentered]
  calc
    _ = (∫ y, h y ^ 2 - h y ∂μ) + (∫ _ : α, (1 / 4 : ℝ) ∂μ) :=
      integral_add (f := fun y => h y ^ 2 - h y) (g := fun _ => (1 / 4 : ℝ))
        (h₂.sub h₁) hConst
    _ = _ := by
      rw [integral_sub h₂ h₁, mean, integral_const, measureReal_univ_eq_one, one_smul]
      ring

/-- Constant first label moment and quarter second moment force an equal split.
This is the Jensen equality step used at the end of §2 and §5 of the paper. -/
theorem label_ae_eq_half
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : α → ℝ} (h₁ : Integrable h μ) (h₂ : Integrable (fun y => h y ^ 2) μ)
    (mean : (∫ y, h y ∂μ) = 1 / 2)
    (second : (∫ y, h y ^ 2 ∂μ) = 1 / 4) :
    h =ᵐ[μ] fun _ => 1 / 2 := by
  have hConst : Integrable (fun _ : α => (1 / 4 : ℝ)) μ := integrable_const _
  have hCentered :
      (fun y => (h y - 1 / 2) ^ 2) = (fun y => h y ^ 2 - h y + (1 / 4 : ℝ)) := by
    funext y
    ring
  have hi : Integrable (fun y => (h y - 1 / 2) ^ 2) μ := by
    rw [hCentered]
    exact (h₂.sub h₁).add hConst
  have hzero : (∫ y, (h y - 1 / 2) ^ 2 ∂μ) = 0 := by
    rw [label_centered_second_moment μ h₁ h₂ mean, second, sub_self]
  have hn : 0 ≤ᵐ[μ] fun y => (h y - 1 / 2) ^ 2 :=
    Eventually.of_forall fun y => sq_nonneg (h y - 1 / 2)
  have hev := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hzero
  filter_upwards [hev] with y hy
  change (h y - 1 / 2) ^ 2 = 0 at hy
  nlinarith

/-- Recover equality of the two measures from the label statistic itself,
without any assumption of absolute continuity of either measure relative to
Lebesgue. The hypothesis `hLabel` says that the label is the density of
one half of the first law relative to the equal mixture. -/
theorem equal_laws_of_label_second
    {α : Type*} [MeasurableSpace α] (μ ν₁ ν₂ : Measure α)
    [IsProbabilityMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hMixture : μ = (ENNReal.ofReal (1 / 2)) • (ν₁ + ν₂))
    {h : α → ℝ} (hLabel : μ.withDensity (fun y => ENNReal.ofReal (h y)) =
      (ENNReal.ofReal (1 / 2)) • ν₁)
    (h₁ : Integrable h μ) (h₂ : Integrable (fun y => h y ^ 2) μ)
    (mean : (∫ y, h y ∂μ) = 1 / 2)
    (second : (∫ y, h y ^ 2 ∂μ) = 1 / 4) :
    ν₁ = ν₂ := by
  let c := ENNReal.ofReal (1 / 2 : ℝ)
  have hc₀ : c ≠ 0 := by simp [c]
  have hcₜ : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : (fun y => ENNReal.ofReal (h y)) =ᵐ[μ] (fun _ => c) := by
    filter_upwards [label_ae_eq_half μ h₁ h₂ mean second] with y hy
    exact congrArg ENNReal.ofReal hy
  have hS : c • μ = c • ν₁ := by
    calc
      c • μ = μ.withDensity (fun _ => c) := (withDensity_const c).symm
      _ = μ.withDensity (fun y => ENNReal.ofReal (h y)) := (withDensity_congr_ae he).symm
      _ = c • ν₁ := hLabel
  have hm : μ = ν₁ := by
    simpa only [smul_smul, ENNReal.inv_mul_cancel hc₀ hcₜ, one_smul] using
      congrArg (fun z : Measure α => c⁻¹ • z) hS
  rw [hm] at hMixture
  apply Measure.ext
  intro s _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ s) (measure_ne_top ν₂ s)).mp
  have hv := congrArg (fun z : Measure α => (z s).toReal) hMixture
  change (ν₁ s).toReal = (((ENNReal.ofReal (1 / 2)) • (ν₁ + ν₂)) s).toReal at hv
  rw [Measure.smul_apply, smul_eq_mul, Measure.add_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ENNReal.toReal_add (measure_ne_top ν₁ s) (measure_ne_top ν₂ s)] at hv
  linarith

/-- Selection of the constant label moment from a strong-approximation
sequence, after separate PDE and trace arguments produce such a sequence. -/
theorem quarter_of_label_L1_approximants
    {α : Type*} [MeasurableSpace α] (μ : ℕ → Measure α)
    [∀ n, IsProbabilityMeasure (μ n)] (h : ℕ → α → ℝ) (c : ℝ)
    (bound : ∀ n, ∀ᵐ y ∂μ n, h n y ∈ Icc 0 1)
    (h₁ : ∀ n, Integrable (h n) (μ n))
    (h₂ : ∀ n, Integrable (fun y => h n y ^ 2) (μ n))
    (hl : ∀ n, Integrable (fun y => |h n y - 1 / 2|) (μ n))
    (mean : ∀ n, (∫ y, h n y ∂μ n) = 1 / 2)
    (second : ∀ n, (∫ y, h n y ^ 2 ∂μ n) = c)
    (ht : Tendsto (fun n => ∫ y, |h n y - 1 / 2| ∂μ n) atTop (𝓝 0)) :
    c = 1 / 4 := by
  have hv (n : ℕ) : (∫ y, (h n y - 1 / 2) ^ 2 ∂μ n) = c - 1 / 4 := by
    rw [label_centered_second_moment (μ n) (h₁ n) (h₂ n) (mean n), second n]
  have hlower : 0 ≤ c - 1 / 4 := by
    rw [← hv 0]
    exact integral_nonneg fun y => sq_nonneg (h 0 y - 1 / 2)
  have hupper (n : ℕ) : c - 1 / 4 ≤ (1 / 2) * ∫ y, |h n y - 1 / 2| ∂μ n := by
    rw [← hv n, ← integral_const_mul]
    have hi : Integrable (fun y => (h n y - 1 / 2) ^ 2) (μ n) := by
      have hh :
          (fun y => (h n y - 1 / 2) ^ 2) =
            (fun y => h n y ^ 2 - h n y + (1 / 4 : ℝ)) := by
        funext y
        ring
      rw [hh]
      exact ((h₂ n).sub (h₁ n)).add (integrable_const _)
    apply integral_mono_ae hi ((hl n).const_mul _)
    filter_upwards [bound n] with y hy
    have hhalf : |h n y - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    calc
      (h n y - 1 / 2) ^ 2 = |h n y - 1 / 2| ^ 2 := by rw [sq_abs]
      _ ≤ (1 / 2) * |h n y - 1 / 2| := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
  have hu : Tendsto (fun n => (1 / 2 : ℝ) * ∫ y, |h n y - 1 / 2| ∂μ n)
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul ht
  linarith [ge_of_tendsto' hu hupper]

/-- The negligible subsequence step in §4, in a cofinal form.  Nonnegative
summable dyadic dissipations cannot be bounded below by a multiple of the
harmonic sequence on an entire tail. -/
theorem dyadic_dissipation_arbitrarily_small
    {d : ℕ → ℝ} (hd : Summable d) (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, ((n : ℝ) + 1) * d n < ε := by
  by_contra hn
  push_neg at hn
  have hdTail : Summable (fun n : ℕ => d (n + N)) :=
    (summable_nat_add_iff N).2 hd
  have hcomp : Summable (fun n : ℕ => ε / (↑(n + N + 1) : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun n => div_nonneg hε.le (by positivity))
      (fun n => by
        apply (div_le_iff₀ (by positivity : 0 < (↑(n + N + 1) : ℝ))).2
        simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hn (n + N) (by omega))
      hdTail
  have hscaled := hcomp.mul_left ε⁻¹
  have hharm : Summable (fun n : ℕ => 1 / (↑(n + (N + 1)) : ℝ)) := by
    convert hscaled using 1
    funext n
    rw [← Nat.add_assoc, ← mul_div_assoc, inv_mul_cancel₀ hε.ne']
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (N + 1)).1 hharm)

/-- Once scalar test pairings converge, the logarithmic-endpoint dyadic
bound forces the pairing of the limit to be zero.  This is the limiting
step in the renormalization argument; it does not assume the dissipation
weight itself tends to zero along the entire sequence. -/
theorem limit_zero_of_dyadic_control
    {d a : ℕ → ℝ} {A C : ℝ} (hd : Summable d) (h₀ : ∀ n, 0 ≤ d n)
    (hC : 0 < C) (hlim : Tendsto a atTop (𝓝 A))
    (hbound : ∀ n, |a n| ≤ C * Real.sqrt (((n : ℝ) + 1) * d n)) :
    A = 0 := by
  by_contra hA
  let δ := |A| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hA)
  have hlt : δ < |A| := half_lt_self (abs_pos.mpr hA)
  have habs : Tendsto (fun n => |a n|) atTop (𝓝 |A|) :=
    continuous_abs.continuousAt.tendsto.comp hlim
  have hv : ∀ᶠ n in atTop, δ < |a n| := habs.eventually (lt_mem_nhds hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hv
  have hε : 0 < (δ / C) ^ 2 := by positivity
  obtain ⟨n, hnn, hn⟩ := dyadic_dissipation_arbitrarily_small hd _ hε N
  have hs := Real.sqrt_lt_sqrt
    (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) (h₀ n)) hn
  rw [Real.sqrt_sq (div_nonneg hδ.le hC.le)] at hs
  have ht := mul_lt_mul_of_pos_left hs hC
  have hp : C * (δ / C) = δ := by field_simp
  rw [hp] at ht
  exact (not_lt_of_ge (hbound n)) (ht.trans (hN n hnn))

/-- Strict two-term weighted AM–GM with possibly zero entries. -/
private theorem weighted_geometric_lt_arithmetic
    {β p q : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≠ q) :
    p ^ β * q ^ (1 - β) < β * p + (1 - β) * q := by
  have h₁ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < (![β, 1 - β] : Fin 2 → ℝ) i := by
    intro i _
    fin_cases i <;> simp <;> linarith
  have h₂ : ∑ i : Fin 2, (![β, 1 - β] : Fin 2 → ℝ) i = 1 := by
    simp [Fin.sum_univ_two]
  have h₃ : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ (![p, q] : Fin 2 → ℝ) i := by
    intro i _
    fin_cases i <;> simp [hp, hq]
  have h := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos _ _ _ h₁ h₂ h₃).2
    ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by simpa using hpq⟩
  simpa [Fin.prod_univ_two, Fin.sum_univ_two] using h

/-- Bernoulli power affinity, the upper bound for a cell and its complement in
the proof of the strong trace lemma. -/
noncomputable def bernoulliAffinity (β : ℝ) (v : ℝ × ℝ) : ℝ :=
  v.1 ^ β * v.2 ^ (1 - β) + (1 - v.1) ^ β * (1 - v.2) ^ (1 - β)

/-- Strict Bernoulli affinity for distinct mass pairs. -/
theorem bernoulliAffinity_lt_one {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    {v : ℝ × ℝ} (hp : v.1 ∈ Icc 0 1) (hq : v.2 ∈ Icc 0 1) (hd : v.1 ≠ v.2) :
    bernoulliAffinity β v < 1 := by
  have hs := weighted_geometric_lt_arithmetic hβ hβ' hp.1 hq.1 hd
  have ht := weighted_geometric_lt_arithmetic hβ hβ'
    (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)
    (show 1 - v.1 ≠ 1 - v.2 by intro he; apply hd; linarith)
  unfold bernoulliAffinity
  linarith [add_lt_add hs ht]

/-- Uniform positivity of the Bernoulli affinity gap away from the diagonal.
This is the compactness step in the proof of the strong trace lemma. -/
theorem bernoulliAffinity_uniform_gap {β η : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℝ × ℝ, v.1 ∈ Icc 0 1 → v.2 ∈ Icc 0 1 →
      η ≤ |v.1 - v.2| → bernoulliAffinity β v ≤ 1 - c := by
  let K : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {v | η ≤ |v.1 - v.2|}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  have hf : Continuous (bernoulliAffinity β) := by
    unfold bernoulliAffinity
    have hγ : 0 ≤ 1 - β := by linarith
    exact (((Real.continuous_rpow_const hβ.le).comp continuous_fst).mul
      ((Real.continuous_rpow_const hγ).comp continuous_snd)).add
      (((Real.continuous_rpow_const hβ.le).comp (continuous_const.sub continuous_fst)).mul
        ((Real.continuous_rpow_const hγ).comp (continuous_const.sub continuous_snd)))
  by_cases hne : K.Nonempty
  · obtain ⟨v₀, hv₀, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
    have hn : v₀.1 ≠ v₀.2 := by
      intro he
      have hvsep : η ≤ |v₀.1 - v₀.2| := hv₀.2
      rw [he, sub_self, abs_zero] at hvsep
      linarith
    have hlt := bernoulliAffinity_lt_one hβ hβ' (v := v₀) hv₀.1.1 hv₀.1.2 hn
    refine ⟨1 - bernoulliAffinity β v₀, sub_pos.mpr hlt, ?_⟩
    intro v hp hq hsep
    have hv : v ∈ K := ⟨⟨hp, hq⟩, hsep⟩
    have hh := hmax hv
    change bernoulliAffinity β v ≤ bernoulliAffinity β v₀ at hh
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro v hp hq hsep
    exact (hne ⟨v, ⟨⟨hp, hq⟩, hsep⟩⟩).elim

#print axioms bernoulliAffinity_uniform_gap
#print axioms conditional_kinetic_defect_l2
#print axioms label_ae_eq_half
#print axioms equal_laws_of_label_second
#print axioms quarter_of_label_L1_approximants
#print axioms dyadic_dissipation_arbitrarily_small
#print axioms limit_zero_of_dyadic_control

end WassersteinHarmonicMapUniqueness
