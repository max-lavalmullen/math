import MathProofs.WassersteinMovingCutoffDualTransfer
import MathProofs.WassersteinSeparatedCapScales

/-! The normalized final density estimate from the actual smooth test
shape. Only the target cap surface mass enters normalization; the
larger graph footprint is used exclusively to control the dual
test measures and is not substituted for the target cap. -/
open Set Metric Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {n : ℕ} {Z : Type*} [MeasurableSpace Z]
local notation "E" => SourceEuclidean n

set_option maxHeartbeats 1800000 in
theorem normalized_closed_cap_density_of_smooth_moving_tests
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
    {r q A S M C : ℝ} (r0 : 0 < r) (q0 : 0 < q) (A0 : 0 ≤ A)
    (S0 : 0 ≤ S) (M0 : 0 ≤ M) (C0 : 0 ≤ C)
    (capArea : σ.real D ≤ S*r^((n:ℝ)-1))
    (hν : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun j ↦ ∫ y, f y ∂cutoffBoundaryMeasure (μj j) χ) atTop
        (𝓝 (∫ y, f y ∂cutoffBoundaryMeasure μ χ)))
    (dual : ∀ᶠ j in atTop, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ tsupport χ →
      (∫ y, f y ∂μj j) ≤
        C*Real.sqrt (A*((M*r^(2-(n:ℝ))*μ.real D)^2*(((q*r)⁻¹)^3*(q*r)^n))) *
        Real.sqrt (∫ x, (f (Fj j x))^2 ∂β)) :
    ∃ (k : E → ℝ) (hk : MemLp k 2 (σ.restrict D)),
      ‖hk.toLp k‖ * Real.sqrt (σ.real D) ≤
        ((C/Real.sqrt K)*(Real.sqrt ((A*((q⁻¹)^3*q^n))*S)*M)) * μ.real D ∧
      ∀ J, MeasurableSet J → J ⊆ D → μ.real J = ∫ x in J, k x ∂σ := by
  let B := Real.sqrt (A*((M*r^(2-(n:ℝ))*μ.real D)^2*(((q*r)⁻¹)^3*(q*r)^n)))
  have B0 : 0 ≤ B := Real.sqrt_nonneg _
  have Kp : 0 < (K:ℝ) := K0
  have C1 : 0 ≤ C*B := mul_nonneg C0 B0
  obtain ⟨k,hk,hkN,rep⟩ := closed_cap_density_of_localized_smooth_moving_tests μj β Fm Fjm hF DU
    χs χc χb plateau K0 hσ C1 hν dual
  refine ⟨k,hk,?_,rep⟩
  have Bbd : B^2 ≤ A*((M*r^(2-(n:ℝ))*μ.real D)^2*(((q*r)⁻¹)^3*(q*r)^n)) := by
    rw [show B^2 = _ from Real.sq_sqrt (by positivity)]
  have scal := normalized_projected_scale_with_fixed_enlargement n r0 q0 A0 S0 M0
    (measureReal_nonneg (μ:=μ) (s:=D)) B0 measureReal_nonneg Bbd capArea
  calc
    _ ≤ ((C*B)/Real.sqrt K)*Real.sqrt (σ.real D) :=
      mul_le_mul_of_nonneg_right hkN (Real.sqrt_nonneg _)
    _ = (C/Real.sqrt K)*(B*Real.sqrt (σ.real D)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left scal (div_nonneg C0 (Real.sqrt_nonneg _))).trans_eq (by ring)

#print axioms normalized_closed_cap_density_of_smooth_moving_tests
end
end WassersteinHarmonicMapUniqueness
