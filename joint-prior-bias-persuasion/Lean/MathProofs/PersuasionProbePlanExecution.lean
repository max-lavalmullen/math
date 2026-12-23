import MathProofs.PersuasionQueryController

/-! Finite-horizon execution of a query plan with two-signal probes.  Its
branch probabilities are the actual marginal test-signal probabilities. -/
namespace JointPriorBiasPersuasion
open Set
open scoped BigOperators
noncomputable section

universe uq uy ur

namespace QueryPlan
variable {Q : Type uq} {Y : Type uy} {R : Type ur}

/-- Expected exploration rounds under a horizon cap. At an active query the
fresh test signal has probability `test q`; otherwise the same query retries. -/
def expectedProbeRounds (test : Q → ℝ) (label : Q → Y) :
    (T : ℕ) → {n : ℕ} → QueryPlan Q Y R n → ℝ
  | 0, _, _ => 0
  | _+1, _, .done _ => 0
  | T+1, _, p@(.ask q next) =>
      1 + (1-test q)*expectedProbeRounds test label T p +
        test q*expectedProbeRounds test label T (next (label q))

theorem expected_probe_rounds_mul_le (test : Q → ℝ) (label : Q → Y) (η : ℝ)
    (hη : 0 ≤ η) (hp : ∀ q, test q ∈ Icc η 1) (T n : ℕ) (p : QueryPlan Q Y R n) :
    η * expectedProbeRounds test label T p ≤ n := by
  induction T generalizing n with
  | zero => simp [expectedProbeRounds]
  | succ T ih =>
    cases p with
    | done => simp [expectedProbeRounds]
    | @ask n q next =>
      let p := test q
      have h₀ : 0 ≤ p := hη.trans (hp q).1
      have h₁ : 0 ≤ 1-p := sub_nonneg.mpr (hp q).2
      simp only [expectedProbeRounds, Nat.cast_succ]
      calc
        η * (1 + (1-p)*expectedProbeRounds test label T (.ask q next) +
            p*expectedProbeRounds test label T (next (label q))) =
          η + (1-p)*(η*expectedProbeRounds test label T (.ask q next)) +
              p*(η*expectedProbeRounds test label T (next (label q))) := by ring
        _ ≤ η + (1-p)*((n:ℝ)+1) + p*(n:ℝ) :=
          add_le_add (add_le_add_left
            (mul_le_mul_of_nonneg_left (by simpa using ih (n+1) (.ask q next)) h₁) η)
            (mul_le_mul_of_nonneg_left (ih n (next (label q))) h₀)
        _ ≤ (n:ℝ)+1 := by
          have h := (hp q).1
          change η ≤ p at h
          nlinarith

theorem expected_probe_rounds_le (test : Q → ℝ) (label : Q → Y) (η : ℝ)
    (hη : 0 < η) (hp : ∀ q, test q ∈ Icc η 1) (T n : ℕ) (p : QueryPlan Q Y R n) :
    expectedProbeRounds test label T p ≤ (n:ℝ)/η := by
  apply (le_div_iff₀ hη).mpr
  rw [mul_comm]
  exact expected_probe_rounds_mul_le test label η hη.le hp T n p

end QueryPlan

variable {I : Type*} [Fintype I]

/-- This is the exact finite-state mixture of a Bernoulli test in each
state, with the two expected continuations for failed and successful tests. -/
theorem state_mixture_of_probe (μ q : I → ℝ) (hμ : ∑ i, μ i=1) (fail hit : ℝ) :
    (∑ i, μ i*((1-q i)*fail+q i*hit)) =
      (1-signalMass μ q)*fail+signalMass μ q*hit := by
  calc
    _ = (∑ i, (μ i-μ i*q i)*fail) + ∑ i,μ i*q i*hit := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ((∑ i, μ i)-(∑ i, μ i*q i))*fail+(∑ i, μ i*q i)*hit := by
      rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.sum_mul]
    _ = _ := by rw [hμ,signalMass]

abbrev NormalizedProbe (I : Type*) [Fintype I] :=
  {q : I → ℝ // q ∈ likelihoodSimplex I}

/-- The actual retry process, with a test signal sampled at probability
`q i` after fresh state `i`. The unknown instance's label answers the probe. -/
def expectedNormalizedProbeRounds {Y : Type uy} {R : Type ur}
    (μ : I → ℝ) (label : NormalizedProbe I → Y) (T : ℕ) {n : ℕ}
    (p : QueryPlan (NormalizedProbe I) Y R n) : ℝ :=
  QueryPlan.expectedProbeRounds (fun q ↦ signalMass μ q.val) label T p

theorem expected_normalized_probe_rounds_le {Y : Type uy} {R : Type ur}
    (μ : I → ℝ) (label : NormalizedProbe I → Y) (η : ℝ)
    (hη : 0 < η) (hμ : ∀ i, η ≤ μ i) (hμ1 : ∑ i, μ i=1) (T n : ℕ)
    (p : QueryPlan (NormalizedProbe I) Y R n) :
    expectedNormalizedProbeRounds μ label T p ≤ (n:ℝ)/η := by
  apply QueryPlan.expected_probe_rounds_le _ _ η hη _ T n
  intro q
  refine ⟨likelihood_probe_mass_bound q.val μ q.property.1 q.property.2 hμ,?_⟩
  unfold signalMass
  rw [← hμ1]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_of_le_one_right (hη.le.trans (hμ i)) (likelihood_probe_mem_unit q.property i).2

/-- A clipped parametrization is a normalized probe at every rational
argument. On the actual bisection interval no clipping changes the chord. -/
def normalizedProbeChord (seed endpoint : NormalizedProbe I) (s : ℚ) : NormalizedProbe I := by
  let θ : ℝ := max 0 (min 1 (s:ℝ))
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hθ1 : θ ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  refine ⟨(1-θ) • seed.val + θ • endpoint.val,?_⟩
  exact likelihood_simplex_convex seed.property endpoint.property
    (sub_nonneg.mpr hθ1) hθ0 (by ring)

theorem normalizedProbeChord_unclipped (seed endpoint : NormalizedProbe I) (s : ℚ)
    (hs : s ∈ Icc (0:ℚ) 1) :
    (normalizedProbeChord seed endpoint s).val =
      (1-(s:ℝ)) • seed.val + (s:ℝ) • endpoint.val := by
  change (1-max 0 (min 1 (s:ℝ))) • seed.val + max 0 (min 1 (s:ℝ)) • endpoint.val = _
  have h0 : (0:ℝ) ≤ s := by exact_mod_cast hs.1
  have h1 : (s:ℝ) ≤ 1 := by exact_mod_cast hs.2
  rw [min_eq_right h1,max_eq_right h0]

/-- Each horizon-calibrated bisection fits in the actual expected-round
budget under fresh-state two-signal probing. -/
theorem expected_normalized_bisection_rounds_le (μ : I → ℝ)
    (label : NormalizedProbe I → Bool) (seed endpoint : NormalizedProbe I)
    (η : ℝ) (hη : 0 < η) (hμ : ∀ i, η ≤ μ i) (hμ1 : ∑ i, μ i=1)
    (T d : ℕ) :
    expectedNormalizedProbeRounds μ label T
      (rationalBisection (normalizedProbeChord seed endpoint) 0 1 (horizonBisectionQueries d T))
        ≤ (((d:ℝ)+3) * (Real.log (2*((T+1:ℕ):ℝ)) / Real.log 2))/η := by
  refine (expected_normalized_probe_rounds_le μ label η hη hμ hμ1 T _ _).trans ?_
  exact div_le_div_of_nonneg_right (horizonBisection_logarithmic d T) hη.le

#print axioms QueryPlan.expected_probe_rounds_le
#print axioms state_mixture_of_probe
#print axioms expected_normalized_probe_rounds_le
#print axioms normalizedProbeChord_unclipped
#print axioms expected_normalized_bisection_rounds_le

end
end JointPriorBiasPersuasion
