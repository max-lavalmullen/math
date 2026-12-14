import MathProofs.WassersteinSpatialActionIntegral
import MathProofs.WassersteinRegularizerPointwiseAction

/-! The entire spatially regularized velocity costs at most the initial
phase action, with the same (not enlarged) temporal weight. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => (Fin q → ℝ)

theorem spatial_regularized_drift_action {Z H : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [CompleteSpace H]
    (ρ : Measure Z) [IsFiniteMeasure ρ] (y : Z → Y) (my : Measurable y)
    {χ : Y → ℝ} (mχ : Measurable χ) (pχ : ∀ z, 0 ≤ χ z)
    (iχ : Integrable χ volume) (nχ : (∫ z, χ z ∂volume) = 1)
    (bχ : ∃ C, 0 ≤ C ∧ ∀ z, χ z ≤ C)
    {w : Z → ℝ} (mw : Measurable w) (pw : ∀ p, 0 ≤ w p)
    (bw : ∃ C, 0 ≤ C ∧ ∀ p, w p ≤ C)
    {v : Z → H} (mv : Measurable v) (iv : Integrable (fun p ↦ ‖v p‖^2) ρ)
    {c : Y → ℝ} (mc : Measurable c) (pc : ∀ z, 0 ≤ c z) :
    let r (z : Y) := (∫ p, χ (z-y p) * w p ∂ρ) + c z
    let j (z : Y) := ∫ p, (χ (z-y p) * w p) • v p ∂ρ
    let b (z : Y) := (r z)⁻¹ • j z
    Integrable (fun z ↦ r z * ‖b z‖^2) volume ∧
      (∫ z, r z * ‖b z‖^2 ∂volume) ≤ ∫ p, w p * ‖v p‖^2 ∂ρ := by
  intro r j b
  let W (z : Y) (p : Z) := χ (z-y p) * w p
  have mW : Measurable (Function.uncurry W) :=
    (mχ.comp (measurable_fst.sub (my.comp measurable_snd))).mul (mw.comp measurable_snd)
  have mr : Measurable r := mW.stronglyMeasurable.integral_prod_right'.measurable.add mc
  have mj : Measurable j :=
    (mW.smul (mv.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have mb : Measurable b := mr.inv.smul mj
  have mI : Measurable (fun z ↦ r z * ‖b z‖^2) := mr.mul (mb.norm.pow_const _)
  obtain ⟨Cχ,nCχ,hCχ⟩ := bχ
  obtain ⟨Cw,nCw,hCw⟩ := bw
  have pW (z p) : 0 ≤ W z p := mul_nonneg (pχ _) (pw _)
  have iA : Integrable (fun p ↦ w p * ‖v p‖^2) ρ :=
    iv.bdd_mul mw.aestronglyMeasurable
      ⟨Cw,fun p ↦ by simpa only [Real.norm_of_nonneg (pw p)] using hCw p⟩
  have A := spatial_regularizer_integral ρ y my mχ pχ iχ nχ ⟨Cχ,hCχ⟩
    (mw.mul (mv.norm.pow_const _)) (fun p ↦ mul_nonneg (pw p) (sq_nonneg _)) iA
  have nI (z) : 0 ≤ r z * ‖b z‖^2 :=
    mul_nonneg (add_nonneg (integral_nonneg (pW z)) (pc z)) (sq_nonneg _)
  have IN (z) : r z * ‖b z‖^2 ≤ ∫ p, χ (z-y p) * (w p * ‖v p‖^2) ∂ρ := by
    have mwz : Measurable (W z) := (mχ.comp (measurable_const.sub my)).mul mw
    have H0 := phase_regularized_drift_action ρ mwz (pW z)
      ⟨Cχ*Cw,fun p ↦ mul_le_mul (hCχ _) (hCw p) (pw p) nCχ⟩ mv iv (pc z)
    simpa only [W,mul_assoc] using H0
  have iI : Integrable (fun z ↦ r z * ‖b z‖^2) volume :=
    A.1.mono' mI.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (nI z)]
      exact IN z)
  exact ⟨iI, (integral_mono iI A.1 IN).trans_eq A.2⟩

#print axioms spatial_regularized_drift_action
end
end WassersteinHarmonicMapUniqueness
