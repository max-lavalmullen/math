import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Approximation in the actual C¹ norm by infinitely smooth compact
tests. The support stays strictly inside the same open test domain. -/
open ContinuousLinearMap Function Metric Set MeasureTheory Filter
open scoped ContDiff Convolution Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem compactC1_smooth_approx {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {U : Set E} (hU : IsOpen U) (hdom : tsupport f ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ x, ‖g x - f x‖ ≤ ε) ∧ (∀ x, ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε) := by
  let μ : Measure E := Measure.addHaar
  have hc' := hc.fderiv (𝕜 := ℝ)
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv le_rfl
  obtain ⟨δ, hδ, hdomδ⟩ := hc.isCompact.exists_cthickening_subset_open hU hdom
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf.continuous) ε hε
  obtain ⟨κ, hκ, hκ'⟩ := Metric.uniformContinuous_iff.mp
    (hc'.uniformContinuous_of_continuous hD) ε hε
  let r := min δ (min η κ)
  have hr : 0 < r := lt_min hδ (lt_min hη hκ)
  have hdr : r ≤ δ := min_le_left ..
  have her : r ≤ η := (min_le_right ..).trans (min_le_left ..)
  have hkr : r ≤ κ := (min_le_right ..).trans (min_le_right ..)
  let φ : ContDiffBump (0 : E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let m : E → ℝ := φ.normed μ
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let g := m ⋆[L, μ] f
  have hcc : HasCompactSupport m := φ.hasCompactSupport_normed
  have hm : LocallyIntegrable m μ := φ.continuous_normed.locallyIntegrable
  refine ⟨g, hcc.contDiff_convolution_left L φ.contDiff_normed hf.continuous.locallyIntegrable,
    hcc.convolution L hc, ?_, ?_, ?_⟩
  · apply (closure_minimal ?_ Metric.isClosed_cthickening).trans hdomδ
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := (support_convolution_subset L hx)
    have har : ‖a‖ < r := by
      have hh : a ∈ Metric.ball 0 r := (φ.support_normed_eq (μ := μ)) ▸ ha
      simpa [Metric.mem_ball,dist_zero_right] using hh
    apply Metric.thickening_subset_cthickening δ _
    apply Metric.mem_thickening_iff.mpr
    refine ⟨b,subset_closure hb, ?_⟩
    simpa [dist_eq_norm] using har.trans_le hdr
  · intro x
    rw [← dist_eq_norm]
    exact φ.dist_normed_convolution_le (μ := μ) hf.continuous.aestronglyMeasurable
      (fun z hz ↦ (hη' ((Metric.mem_ball.mp hz).trans_le her)).le)
  · intro x
    rw [← dist_eq_norm, (hc.hasFDerivAt_convolution_right L hm hf x).fderiv]
    have e : L.precompR E = (lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) := by
      ext a b c
      rfl
    rw [e]
    exact φ.dist_normed_convolution_le (μ := μ) hD.aestronglyMeasurable
      (fun z hz ↦ (hκ' ((Metric.mem_ball.mp hz).trans_le hkr)).le)

#print axioms compactC1_smooth_approx
end
end WassersteinHarmonicMapUniqueness
