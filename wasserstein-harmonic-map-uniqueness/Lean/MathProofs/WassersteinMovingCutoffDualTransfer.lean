import MathProofs.WassersteinSmoothDualToCutoffContinuous
import MathProofs.WassersteinCutoffWeakConvergence
import MathProofs.WassersteinMovingGraphReverseHolder

/-! Bridge between the smooth compact tests used by Green's identity
and the bounded continuous tests used by the moving-graph limit. Neither
sharp cutoff test functions nor surface Jacobian convergence enter. -/
open Set Metric Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]
local notation "E" => SourceEuclidean d

set_option maxHeartbeats 1800000 in
theorem closed_cap_density_of_localized_smooth_moving_tests
    {μ σ : Measure E} (μj : ℕ → Measure E)
    [IsProbabilityMeasure μ] [∀ j, IsProbabilityMeasure (μj j)] [IsFiniteMeasure σ]
    (β : Measure Z) [IsFiniteMeasure β] {F : Z → E} {Fj : ℕ → Z → E}
    (Fm : Measurable F) (Fjm : ∀ j, Measurable (Fj j))
    (hF : ∀ᵐ x ∂β, Tendsto (fun j ↦ Fj j x) atTop (𝓝 (F x)))
    {D U : Set E} (DU : D ⊆ U)
    {χ : E → ℝ} (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ)
    (χb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (plateau : ∀ x ∈ D, χ x = 1)
    [(cutoffBoundaryMeasure μ χ + σ.restrict U).WeaklyRegular]
    {K : ℝ≥0} (K0 : 0 < K) (hσ : K • (β.map F) ≤ σ.restrict U)
    {A : ℝ} (A0 : 0 ≤ A)
    (hν : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun j ↦ ∫ y, f y ∂cutoffBoundaryMeasure (μj j) χ) atTop
        (𝓝 (∫ y, f y ∂cutoffBoundaryMeasure μ χ)))
    (dual : ∀ᶠ j in atTop, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ tsupport χ →
      (∫ y, f y ∂μj j) ≤ A*Real.sqrt (∫ x, (f (Fj j x))^2 ∂β)) :
    ∃ (k : E → ℝ) (hk : MemLp k 2 (σ.restrict D)),
      ‖hk.toLp k‖ ≤ A / Real.sqrt K ∧
      ∀ J, MeasurableSet J → J ⊆ D → μ.real J = ∫ x in J, k x ∂σ := by
  let ν := cutoffBoundaryMeasure μ χ
  let νj j := cutoffBoundaryMeasure (μj j) χ
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ
    (cutoffBoundaryMeasure_le (fun x => (χb x).2))
  have eq (J : Set E) (Jm : MeasurableSet J) (sub : J ⊆ D) : μ.real J = ν.real J := by
    unfold Measure.real
    rw [cutoffBoundaryMeasure_eq_on_plateau Jm (fun x hx => plateau x (sub hx))]
  apply closed_cap_density_of_moving_projected_tests νj β Fm Fjm hF DU eq K0 hσ A0
    hν
  intro f
  filter_upwards [dual] with j hj
  let proj := β.map (Fj j)
  haveI : IsFiniteMeasure proj := Measure.isFiniteMeasure_map β (Fj j)
  have D' (g : E → ℝ) (gs : ContDiff ℝ ∞ g) (gc : HasCompactSupport g) (sub : tsupport g ⊆ tsupport χ) :
      (∫ y, g y ∂μj j) ≤ A*Real.sqrt (∫ y, (g y)^2 ∂proj) := by
    rw [integral_map (Fjm j).aemeasurable ((gs.continuous.pow 2).aestronglyMeasurable)]
    exact hj g gs gc sub
  have h := localized_smooth_dual_to_bounded_continuous (μj j) proj χs χc D' f
  have bf : Integrable (fun y => (f y)^2) proj :=
    Integrable.of_bound (f.continuous.pow 2).aestronglyMeasurable (‖f‖^2)
      (ae_of_all _ fun y => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm y) 2)
  have P (y : E) : (χ y*f y)^2 ≤ (f y)^2 := by
    rw [mul_pow]
    have c : χ y ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (χb y).1 (χb y).2 _
    exact (mul_le_mul_of_nonneg_right c (sq_nonneg (f y))).trans_eq (by ring)
  have bg : Integrable (fun y => (χ y*f y)^2) proj :=
    Integrable.of_bound ((χs.continuous.mul f.continuous).pow 2).aestronglyMeasurable (‖f‖^2)
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have B := pow_le_pow_left₀ (norm_nonneg (f y)) (f.norm_coe_le_norm y) 2
        rw [Real.norm_eq_abs,sq_abs] at B
        exact (P y).trans B)
  have hb : (∫ y, (χ y*f y)^2 ∂proj) ≤ ∫ y, (f y)^2 ∂proj :=
    integral_mono bg bf P
  rw [cutoffBoundaryMeasure_integral_eq χs.continuous.measurable (fun x => (χb x).1)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) A0)

#print axioms closed_cap_density_of_localized_smooth_moving_tests
end
end WassersteinHarmonicMapUniqueness
