import MathProofs.WassersteinGaussianLabelSourceLimit

/-! Weighted test limits from the genuine L¹ label limit, for any
bounded measurable test on a finite source region. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem realHeatLabelStatistic_test_limit {d q : ℕ}
    (μ ν : Kernel (Coord d) (Coord q)) [IsMarkovKernel μ] [IsMarkovKernel ν]
    (U : Set (Coord d)) (hUf : volume U ≠ ⊤)
    {ψ : Coord d → ℝ} (mψ : Measurable ψ) {B : ℝ} (hB : 0 ≤ B)
    (bψ : ∀ x, |ψ x| ≤ B) :
    Tendsto (fun t ↦ ∫ x in U, realHeatLabelStatistic (μ x) (ν x) t*ψ x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in U, rawSourceLabelStatistic μ ν x*ψ x)) := by
  let V := (volume : Measure (Coord d)).restrict U
  haveI : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ]; exact hUf.lt_top⟩
  let F (t : ℝ) (x : Coord d) := realHeatLabelStatistic (μ x) (ν x) t*ψ x
  let G (x : Coord d) := rawSourceLabelStatistic μ ν x*ψ x
  have mF (t : ℝ) : Measurable (F t) :=
    (realHeatLabelStatistic_source_measurable μ ν t).mul mψ
  have mG : Measurable G := (rawSourceLabelStatistic_measurable μ ν).mul mψ
  have hG : Integrable G V := by
    refine (integrable_const B).mono' mG.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    obtain ⟨a,b⟩ := rawSourceLabelStatistic_bound μ ν x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg a]
    exact (mul_le_mul b (bψ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have ev : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hb : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ x ∂V, ‖F t x‖ ≤ B := ev.mono fun t ht ↦
    Eventually.of_forall fun x ↦ by
      obtain ⟨a,b⟩ := realHeatLabelStatistic_bounds (μ x) (ν x) ht
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg a]
      exact (mul_le_mul b (bψ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _ ↦ B)
    (Eventually.of_forall fun t ↦ (mF t).aestronglyMeasurable) hb (integrable_const _)
  exact Eventually.of_forall fun x ↦
    (realHeatLabelStatistic_tendsto_original (μ x) (ν x)).mul tendsto_const_nhds

#print axioms realHeatLabelStatistic_test_limit
end
end WassersteinHarmonicMapUniqueness
