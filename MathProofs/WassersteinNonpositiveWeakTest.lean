import MathProofs.WassersteinWeakDerivativeMollification

/-! A locally integrable function whose nonnegative interior test
pairings are nonpositive is nonpositive almost everywhere.
This is the final weak-to-a.e. step of the entropy comparison. -/
open MeasureTheory ContinuousLinearMap Set Filter
open scoped ContDiff Convolution Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem ae_nonpositive_of_smooth_tests {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {g : E → ℝ} (ig : LocallyIntegrable g μ)
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∀ x, 0 ≤ ψ x) → (∫ x,g x*ψ x ∂μ) ≤ 0) :
    ∀ᵐ x ∂μ.restrict Ω, g x ≤ 0 := by
  let φ (n : ℕ) : ContDiffBump (0:E) :=
    let r := (1:ℝ)/((n:ℝ)+1)
    have rp : 0 < r := by dsimp [r]; positivity
    ⟨r/2,r,half_pos rp,half_lt_self rp⟩
  have Tr : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have Ra : ∀ᶠ n in atTop, (φ n).rOut ≤ (2:ℝ)*(φ n).rIn :=
    Eventually.of_forall fun n ↦ by dsimp [φ]; linarith
  have ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ mollReal μ (φ n) g x) atTop (𝓝 (g x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable Tr Ra ig
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  filter_upwards [ae] with x gx hx
  obtain ⟨r,r0,rΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  apply le_of_tendsto gx
  have ev := Tr.eventually (Iio_mem_nhds r0)
  filter_upwards [ev] with n hn
  let ψ (y : E) := (φ n).normed μ (x-y)
  have smooth : ContDiff ℝ ∞ ψ := (φ n).contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have compact : HasCompactSupport ψ :=
    (φ n).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  have sup : tsupport ψ ⊆ Ω := by
    have Q : tsupport ψ ⊆ Metric.closedBall x (φ n).rOut := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      have s : x-y ∈ Function.support ((φ n).normed μ) := hy
      rw [(φ n).support_normed_eq] at s
      apply Metric.ball_subset_closedBall
      rw [Metric.mem_ball,dist_comm,dist_eq_norm]
      simpa only [Metric.mem_ball,dist_zero_right] using s
    exact Q.trans ((Metric.closedBall_subset_ball hn).trans rΩ)
  have B := h ψ smooth compact sup (fun y ↦ (φ n).nonneg_normed (x-y))
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have eL : L.flip = L := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  have H : mollReal μ (φ n) g = g ⋆[L,μ] (φ n).normed μ := by
    change (φ n).normed μ ⋆[L,μ] g = _
    rw [← convolution_flip,eL]
  rw [H]
  exact B

#print axioms ae_nonpositive_of_smooth_tests
end
end WassersteinHarmonicMapUniqueness
