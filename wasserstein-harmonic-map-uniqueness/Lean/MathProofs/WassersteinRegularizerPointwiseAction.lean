import MathProofs.WassersteinFiniteMassAction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Exact Jensen bound for a bounded density weight on a finite phase law.
The extra nonnegative stationary density only improves the action bound. -/
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {Z H : Type*} [MeasurableSpace Z] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem phase_weighted_momentum_action (ρ : Measure Z) [IsFiniteMeasure ρ]
    {w : Z → ℝ} (mw : Measurable w) (nw : ∀ p, 0 ≤ w p)
    (bw : ∃ C, ∀ p, w p ≤ C)
    {v : Z → H} (mv : Measurable v) (iv : Integrable (fun p ↦ ‖v p‖^2) ρ)
    {r : ℝ} (hr : (∫ p, w p ∂ρ) ≤ r) :
    ‖∫ p, w p • v p ∂ρ‖^2 / r ≤ ∫ p, w p * ‖v p‖^2 ∂ρ := by
  obtain ⟨C,hC⟩ := bw
  have b : ∃ K, ∀ p, ‖w p‖ ≤ K :=
    ⟨C,fun p ↦ by simpa only [Real.norm_of_nonneg (nw p)] using hC p⟩
  have iw : Integrable w ρ := by
    simpa only [mul_one] using (integrable_const (1 : ℝ) (μ:=ρ)).bdd_mul mw.aestronglyMeasurable b
  let m := ρ.withDensity (fun p ↦ ENNReal.ofReal (w p))
  letI : IsFiniteMeasure m := isFiniteMeasure_withDensity_ofReal iw.hasFiniteIntegral
  have hm : ∀ᵐ p ∂ρ, ENNReal.ofReal (w p) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have mv' : AEStronglyMeasurable v m := by
    exact mv.aestronglyMeasurable
  have iA : Integrable (fun p ↦ ‖v p‖^2) m := by
    apply (integrable_withDensity_iff_integrable_smul' mw.ennreal_ofReal hm).mpr
    simpa only [ENNReal.toReal_ofReal (nw _), smul_eq_mul] using
      iv.bdd_mul mw.aestronglyMeasurable b
  have mass : m.real univ = ∫ p, w p ∂ρ := by
    rw [measureReal_def, show m = _ from rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal iw (ae_of_all _ nw),
      ENNReal.toReal_ofReal (integral_nonneg nw)]
  have M := smoothed_momentum_action_bound
    ((memLp_two_iff_integrable_sq_norm mv').mpr iA) (mass.trans_le hr)
  change ‖∫ p, v p ∂ρ.withDensity (fun p ↦ ENNReal.ofReal (w p))‖^2 / r ≤
    ∫ p, ‖v p‖^2 ∂ρ.withDensity (fun p ↦ ENNReal.ofReal (w p)) at M
  rw [integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal hm v,
    integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal hm (fun p ↦ ‖v p‖^2)] at M
  simpa only [ENNReal.toReal_ofReal (nw _), smul_eq_mul] using M

theorem phase_regularized_drift_action (ρ : Measure Z) [IsFiniteMeasure ρ]
    {w : Z → ℝ} (mw : Measurable w) (nw : ∀ p, 0 ≤ w p)
    (bw : ∃ C, ∀ p, w p ≤ C)
    {v : Z → H} (mv : Measurable v) (iv : Integrable (fun p ↦ ‖v p‖^2) ρ)
    {c : ℝ} (hc : 0 ≤ c) :
    let r := (∫ p, w p ∂ρ) + c
    let j := ∫ p, w p • v p ∂ρ
    let b := r⁻¹ • j
    r * ‖b‖^2 ≤ ∫ p, w p * ‖v p‖^2 ∂ρ := by
  intro r j b
  have nr : 0 ≤ r := add_nonneg (integral_nonneg nw) hc
  have hn : (∫ p, w p ∂ρ) ≤ r := le_add_of_nonneg_right hc
  have H0 := phase_weighted_momentum_action ρ mw nw bw mv iv hn
  change ‖j‖^2 / r ≤ _ at H0
  calc
    r * ‖b‖^2 = ‖j‖^2 / r := by
      rcases nr.eq_or_lt with e|e
      · simp [← e]
      · rw [show ‖b‖ = r⁻¹ * ‖j‖ from by
          simp [b, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr nr)]]
        field_simp [e.ne'] <;> ring
    _ ≤ _ := H0

#print axioms phase_weighted_momentum_action
#print axioms phase_regularized_drift_action
end
end WassersteinHarmonicMapUniqueness
