import MathProofs.WassersteinReverseHolderContinuousTests

/-! A local test measure may be cut off in a wider cap, without
testing a sharp moving boundary. Its L² density on the larger cap
restricts to the exact desired closed-cap representation. -/
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Y : Type*} [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y]

set_option maxHeartbeats 1150000 in
theorem local_L2_density_of_wide_cap_continuous_test {μ ν σ : Measure Y}
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] {D U : Set Y} (DU : D ⊆ U)
    [(ν + σ.restrict U).WeaklyRegular]
    (eq : ∀ J, MeasurableSet J → J ⊆ D → μ.real J = ν.real J)
    {A : ℝ} (A0 : 0 ≤ A)
    (tests : ∀ f : BoundedContinuousFunction Y ℝ, (∫ x, f x ∂ν) ≤
      A*Real.sqrt (∫ x in U, (f x)^2 ∂σ)) :
    ∃ (k : Y → ℝ) (hk : MemLp k 2 (σ.restrict D)),
      ‖hk.toLp k‖ ≤ A ∧
      ∀ J, MeasurableSet J → J ⊆ D → μ.real J = ∫ x in J, k x ∂σ := by
  let σU := σ.restrict U
  let k (x : Y) := (ν.rnDeriv σU x).toReal
  obtain ⟨ha,hp,hb⟩ := finiteMeasure_L2_density_of_continuous_tests (μ:=ν) (σ:=σU) A0 tests
  have hpD : MemLp k 2 (σ.restrict D) := hp.mono_measure (Measure.restrict_mono_set σ DU)
  refine ⟨k,hpD,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) A0
    rw [real_L2_norm_sq_eq_integral_memLp hpD]
    have H : (∫ x in D, k x^2 ∂σ) ≤ ∫ x in U, k x^2 ∂σ :=
      setIntegral_mono_set hp.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
        (ae_of_all _ fun _ hx ↦ DU hx)
    exact H.trans hb
  · intro J Jm JD
    rw [eq J Jm JD,← Measure.setIntegral_toReal_rnDeriv ha J]
    change (∫ x, k x ∂σU.restrict J) = _
    rw [Measure.restrict_restrict_of_subset (JD.trans DU)]

#print axioms local_L2_density_of_wide_cap_continuous_test
end
end WassersteinHarmonicMapUniqueness
