import MathProofs.WassersteinDirichletMaximum
import MathProofs.WassersteinEuclideanWeakPoisson

/-! Order preservation and nonnegativity for the actual weak Poisson solver. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)

theorem euclidean_weak_poisson_monotone {Ω : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {F G : U} (hFG : ∀ᵐ x ∂ℒ, F x ≤ G x)
    (a c : zeroDirichletGraph Ω)
    (ha : ∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) =
      ∫ x : E, F x * b.val.1 x)
    (hc : ∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (c.val.2 x) (b.val.2 x)) =
      ∫ x : E, G x * b.val.1 x) :
    ∀ᵐ x ∂ℒ, a.val.1 x ≤ c.val.1 x := by
  have hsub : ∀ b : zeroDirichletGraph Ω, (∀ᵐ x ∂ℒ, 0 ≤ b.val.1 x) →
      (∫ x : E, inner ℝ ((a-c).val.2 x) (b.val.2 x)) ≤ 0 := by
    intro b h₀
    rw [← L2.inner_def]
    change inner ℝ (a.val.2-c.val.2) b.val.2 ≤ 0
    rw [inner_sub_left, L2.inner_def, L2.inner_def, ha b, hc b, sub_nonpos]
    have hF := L2.integrable_inner (𝕜 := ℝ) F b.val.1
    have hG := L2.integrable_inner (𝕜 := ℝ) G b.val.1
    apply integral_mono_ae _ _ ?_
    · simpa [RCLike.inner_apply, mul_comm] using hF
    · simpa [RCLike.inner_apply, mul_comm] using hG
    · filter_upwards [hFG, h₀] with x h₁ h₂
      exact mul_le_mul_of_nonneg_right h₁ h₂
  have q := dirichlet_test_upper hR hΩ hd (K := 0) le_rfl (a-c) hsub
  change ∀ᵐ x ∂ℒ, (a.val.1-c.val.1) x ≤ 0 at q
  filter_upwards [q, Lp.coeFn_sub a.val.1 c.val.1] with x hx hy
  rw [hy] at hx
  exact sub_nonpos.mp hx

theorem euclidean_weak_poisson_nonnegative {Ω : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : Ω ⊆ Metric.closedBall 0 R) (hd : 0 < d)
    {F : U} (hF : ∀ᵐ x ∂ℒ, 0 ≤ F x) (a : zeroDirichletGraph Ω)
    (ha : ∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) =
      ∫ x : E, F x * b.val.1 x) :
    ∀ᵐ x ∂ℒ, 0 ≤ a.val.1 x := by
  have q := Lp.coeFn_zero ℝ 2 ℒ
  have ho : ∀ᵐ x ∂ℒ, (0 : U) x ≤ F x := by
    filter_upwards [q,hF] with x h₁ h₂
    simpa [h₁] using h₂
  have hzero (b : zeroDirichletGraph Ω) :
      (∫ x : E, inner ℝ ((0 : zeroDirichletGraph Ω).val.2 x) (b.val.2 x)) =
        ∫ x : E, (0 : U) x * b.val.1 x := by
    rw [← L2.inner_def]
    change inner ℝ (0 : Lp E 2 ℒ) b.val.2 = _
    rw [inner_zero_left]
    symm
    exact integral_eq_zero_of_ae (q.mono fun x h ↦ by change (0 : U) x * b.val.1 x = 0; rw [h]; exact zero_mul _)
  have t := euclidean_weak_poisson_monotone hR hΩ hd ho 0 a hzero ha
  filter_upwards [q,t] with x h₁ h₂
  change (0 : U) x ≤ a.val.1 x at h₂
  simpa [h₁] using h₂

#print axioms euclidean_weak_poisson_monotone
#print axioms euclidean_weak_poisson_nonnegative
end
end WassersteinHarmonicMapUniqueness
