import MathProofs.WassersteinNonlocalEVIJoin

/-! The pair-integrability assumptions in the nonlocal EVI comparison
follow from bounded measurable kernel data on a finite-volume source. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem lmtvPairIntegrable_of_bounded_measurable
    {Ω : Set E} (hΩ : MeasurableSet Ω) (hV : ℒ Ω < ∞) (t : ℝ)
    {A : E → E → ℝ} (hA : Measurable (Function.uncurry A))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖A x y‖ ≤ C) :
    LmtvPairIntegrable Ω t A := by
  let ν := (ℒ).restrict Ω
  haveI : IsFiniteMeasure ν := ⟨by rw [show ν univ = ℒ Ω by exact Measure.restrict_apply_univ Ω]; exact hV⟩
  let K := {p : E × E | dist p.2 p.1 ≤ t}
  have hK : MeasurableSet K := measurableSet_le (continuous_snd.dist continuous_fst).measurable measurable_const
  let B := K.indicator (Function.uncurry A)
  have hB : StronglyMeasurable B := (hA.indicator hK).stronglyMeasurable
  let J (x : E) := ∫ y in Ω ∩ Metric.closedBall x t, A x y
  have j (x : E) : J x = ∫ y : E, B (x,y) ∂ν := by
    have hh : (fun y : E ↦ B (x,y)) = (Metric.closedBall x t).indicator (A x) := by
      funext y
      rfl
    rw [hh, integral_indicator Metric.isClosed_closedBall.measurableSet]
    change ∫ y, A x y ∂((ℒ).restrict (Ω ∩ Metric.closedBall x t)) =
      ∫ y, A x y ∂(ν.restrict (Metric.closedBall x t))
    simp only [ν]
    rw [Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet, inter_comm]
  have iX (x : E) (hx : x ∈ Ω) :
      IntegrableOn (A x) (Ω ∩ Metric.closedBall x t) ℒ := by
    let η := (ℒ).restrict (Ω ∩ Metric.closedBall x t)
    have hη : η univ < ∞ := by
      rw [show η univ = ℒ (Ω ∩ Metric.closedBall x t) by exact Measure.restrict_apply_univ (Ω ∩ Metric.closedBall x t)]
      exact (measure_mono inter_subset_left).trans_lt hV
    haveI : IsFiniteMeasure η := ⟨hη⟩
    have M : Measurable (A x) := hA.comp (measurable_const.prodMk measurable_id)
    change Integrable (A x) η
    apply (integrable_const (μ := η) C).mono' M.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := ℒ) (hΩ.inter Metric.isClosed_closedBall.measurableSet)] with y hy
    exact hb x hx y hy.1
  refine ⟨iX, ?_⟩
  change Integrable J ν
  have jm : StronglyMeasurable J := by
    have h' := hB.integral_prod_right' (ν := ν)
    rw [funext j]; exact h'
  apply (integrable_const (μ := ν) (ν.real univ*C)).mono' jm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := ℒ) hΩ] with x hx
  have meas : Measurable (fun y : E ↦ B (x,y)) := hB.measurable.comp (measurable_const.prodMk measurable_id)
  have bound : ∀ᵐ y ∂ν, ‖B (x,y)‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := ℒ) hΩ] with y hy
    by_cases h : (x,y) ∈ K
    · simp only [B, indicator_of_mem h]
      exact hb x hx y hy
    · simp [B, indicator_of_notMem h, hC]
  have iB : Integrable (fun y : E ↦ B (x,y)) ν :=
    (integrable_const (μ := ν) C).mono' meas.aestronglyMeasurable bound
  rw [j x]
  calc
    _ ≤ ∫ y : E, ‖B (x,y)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : E, C ∂ν := integral_mono_ae iB.norm (integrable_const _) bound
    _ = _ := by simp [integral_const, smul_eq_mul]

#print axioms lmtvPairIntegrable_of_bounded_measurable
end
end WassersteinHarmonicMapUniqueness
