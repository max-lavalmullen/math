import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Iterating a localized comparison at geometric scales. The error
term may be any fixed boundary-data error on the initial cap. -/
open Set Filter Metric
open scoped Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [PseudoMetricSpace E]

theorem boundary_contraction_geometry {Ω : Set E} {y : E} {f : E → ℝ}
    {b M R τ ρ : ℝ} (R0 : 0 < R) (τ1 : 1 ≤ τ) (ρ0 : 0 ≤ ρ)
    (h : ∀ x ∈ Ω, dist x y ≤ R → f x ≤ b+M)
    (step : ∀ r ∈ Ioc (0:ℝ) R, ∀ A ≥ 0,
      (∀ x ∈ Ω, dist x y ≤ r → f x ≤ b+A) →
      ∀ x ∈ Ω, dist x y ≤ r/τ → f x ≤ b+ρ*A)
    (M0 : 0 ≤ M) :
    ∀ n : ℕ, ∀ x ∈ Ω, dist x y ≤ R/τ^n → f x ≤ b+ρ^n*M := by
  have τ0 : 0 < τ := by linarith
  intro n
  induction n with
  | zero => simpa only [pow_zero,div_one,one_mul] using h
  | succ n ih =>
    have r0 : 0 < R/τ^n := by positivity
    have rR : R/τ^n ≤ R :=
      div_le_self R0.le (one_le_pow₀ τ1)
    have A0 : 0 ≤ ρ^n*M := mul_nonneg (pow_nonneg ρ0 _) M0
    have q := step (R/τ^n) ⟨r0,rR⟩ _ A0 ih
    intro x hx hdx
    have er : R/τ^(n+1) = (R/τ^n)/τ := by rw [pow_succ,div_div]
    have eA : ρ*(ρ^n*M) = ρ^(n+1)*M := by rw [pow_succ]; ring
    rw [er] at hdx
    simpa only [eA] using q x hx hdx

theorem boundary_contraction_eventually_le {Ω : Set E} {y : E} {f : E → ℝ}
    {b M R τ ρ : ℝ} (R0 : 0 < R) (τ1 : 1 ≤ τ) (ρ0 : 0 ≤ ρ)
    (ρ1 : ρ < 1) (M0 : 0 ≤ M) (h : ∀ x ∈ Ω, dist x y ≤ R → f x ≤ b+M)
    (step : ∀ r ∈ Ioc (0:ℝ) R, ∀ A ≥ 0,
      (∀ x ∈ Ω, dist x y ≤ r → f x ≤ b+A) →
      ∀ x ∈ Ω, dist x y ≤ r/τ → f x ≤ b+ρ*A)
    {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝[Ω] y, f x < b+ε := by
  have P := boundary_contraction_geometry R0 τ1 ρ0 h step M0
  have lim : Tendsto (fun n : ℕ ↦ ρ^n*M) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).mul_const M
  obtain ⟨n,hn⟩ := (lim.eventually (Iio_mem_nhds ε0)).exists
  have r0 : 0 < R/τ^n := div_pos R0 (pow_pos (zero_lt_one.trans_le τ1) _)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y r0)] with x hx xd
  exact (P n x hx (le_of_lt xd)).trans_lt (add_lt_add_left hn _)

#print axioms boundary_contraction_geometry
#print axioms boundary_contraction_eventually_le
end
end WassersteinHarmonicMapUniqueness
