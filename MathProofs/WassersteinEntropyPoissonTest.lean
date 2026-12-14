import MathProofs.WassersteinPoissonBounded

/-! The beginning of the entropy comparison in the paper: given its
nonnegative smooth compactly supported source, the actual weak Poisson
test exists uniquely and satisfies an almost-everywhere uniform bound. -/
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem entropy_poisson_smooth_test {Ω : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hΩ : Ω ⊆ Metric.closedBall 0 R) (hmΩ : MeasurableSet Ω) (hd : 0 < d)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hpos : ∀ x, 0 ≤ ψ x) :
    ∃! a : zeroDirichletGraph Ω,
      (∀ b : zeroDirichletGraph Ω, (∫ x : E, inner ℝ (a.val.2 x) (b.val.2 x)) =
        ∫ x : E, ψ x * b.val.1 x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂ℒ, 0 ≤ a.val.1 x ∧ a.val.1 x ≤ C := by
  let m := smooth_test_l2 hψ hc
  let F := m.toLp ψ
  have same (b : zeroDirichletGraph Ω) :
      (∫ x : E, F x * b.val.1 x) = ∫ x : E, ψ x * b.val.1 x :=
    integral_congr_ae (m.coeFn_toLp.mono fun x hx ↦ congrArg (· * b.val.1 x) hx)
  obtain ⟨a,ha,hu⟩ := euclidean_weak_poisson_exists_unique hR hΩ hd F
  refine ⟨a,⟨fun b ↦ (ha b).trans (same b),?_⟩,?_⟩
  · obtain ⟨M,hM⟩ := (hψ.continuous.bddAbove_range_of_hasCompactSupport hc)
    have hM₀ : 0 ≤ M := (hpos 0).trans (hM (mem_range_self 0))
    have hFpos : ∀ᵐ x ∂ℒ, 0 ≤ F x :=
      m.coeFn_toLp.mono fun x hx ↦ by change F x = ψ x at hx; rw [hx]; exact hpos x
    have hFb : ∀ᵐ x ∂ℒ, F x ≤ M :=
      m.coeFn_toLp.mono fun x hx ↦ by change F x = ψ x at hx; rw [hx]; exact hM (mem_range_self x)
    refine ⟨M*(R+2)^2/2,by positivity,?_⟩
    exact euclidean_weak_poisson_pointwise_bounds hR hΩ hmΩ hd hM₀ hFpos
      (ae_mono Measure.restrict_le_self hFb) a ha
  · intro z hz
    exact hu z (fun b ↦ (hz.1 b).trans (same b).symm)

#print axioms entropy_poisson_smooth_test
end
end WassersteinHarmonicMapUniqueness
