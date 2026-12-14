import MathProofs.WassersteinConvexProjection
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Smooth 1-Lipschitz convex-target approximants, with a uniform error
bound and their actual range in the target. They need not fix the target;
only their limit is the nearest-point retraction. -/
open Set MeasureTheory ContinuousLinearMap Metric Filter
open scoped ContDiff ENNReal Convolution Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem convex_target_smooth_approx {D : Set E} (hD : Convex ℝ D)
    (hcl : IsClosed D) {P : E → E} (hP : ∀ x, P x ∈ D)
    (hL : LipschitzWith 1 P) {r : ℝ} (hr : 0 < r) :
    ∃ Q : E → E, ContDiff ℝ ∞ Q ∧ (∀ x, Q x ∈ D) ∧ LipschitzWith 1 Q ∧
      (∀ x, ‖Q x-P x‖ ≤ r) ∧ (∀ x, ‖fderiv ℝ Q x‖ ≤ 1) := by
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let m := φ.normed μ
  let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (m x)
  let ν := μ.withDensity w
  let Q : E → E := m ⋆[lsmul ℝ ℝ, μ] P
  have cm : Continuous m := φ.continuous_normed
  have hm₀ (x : E) : 0 ≤ m x := φ.nonneg_normed (μ := μ) x
  have hm : Integrable m μ := φ.integrable_normed
  have hmw : Measurable w := cm.measurable.ennreal_ofReal
  haveI : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (m x) ∂μ) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hm (Eventually.of_forall hm₀)]
    simp [m,φ.integral_normed]
  have cP := hL.continuous
  have hpc (x : E) : Continuous (fun t ↦ P (x-t)) :=
    cP.comp (continuous_const.sub continuous_id)
  have hμ (x : E) : Integrable (fun t ↦ m t • P (x-t)) μ :=
    ((cm.smul (hpc x)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.smul_right))
  have hν (x : E) : Integrable (fun t ↦ P (x-t)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hmw
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
    simpa only [w,ENNReal.toReal_ofReal (hm₀ _)] using hμ x
  have Qint (x : E) : Q x = ∫ t, P (x-t) ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hmw
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [w,ENNReal.toReal_ofReal (hm₀ _)]
    rfl
  have hQL : LipschitzWith 1 Q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,Qint,Qint,← integral_sub (hν x) (hν y)]
    calc
      _ ≤ ∫ t, ‖P (x-t)-P (y-t)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : E, ‖x-y‖ ∂ν := by
        apply integral_mono ((hν x).sub (hν y)).norm (integrable_const _)
        intro t
        have H := hL.norm_sub_le (x-t) (y-t)
        rw [show x-t-(y-t) = x-y by abel] at H
        simpa only [NNReal.coe_one,one_mul] using H
      _ = _ := by simp
  refine ⟨Q,φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
    cP.locallyIntegrable, ?_,hQL,?_,?_⟩
  · intro x
    rw [Qint]
    exact hD.integral_mem hcl (Eventually.of_forall fun t ↦ hP (x-t)) (hν x)
  · intro x
    rw [← dist_eq_norm]
    apply φ.dist_normed_convolution_le (μ := μ) cP.aestronglyMeasurable
    intro z hz
    have H := hL.dist_le_mul z x
    rw [NNReal.coe_one,one_mul] at H
    exact H.trans (Metric.mem_ball.mp hz).le
  · intro x
    simpa only [NNReal.coe_one] using (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hQL)

#print axioms convex_target_smooth_approx
end
end WassersteinHarmonicMapUniqueness
