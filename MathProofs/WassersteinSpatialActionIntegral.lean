import MathProofs.WassersteinSpatialRegularizerMass
import Mathlib.MeasureTheory.Integral.Prod

/-! The real nonnegative action has no normalization loss under spatial
mollification. Finiteness is imposed before using the Bochner integral. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {q : ℕ}
local notation "Y" => (Fin q → ℝ)

theorem spatial_regularizer_integral {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [SFinite ρ] (y : Z → Y) (my : Measurable y)
    {χ : Y → ℝ} (mχ : Measurable χ) (pχ : ∀ z, 0 ≤ χ z)
    (iχ : Integrable χ volume) (nχ : (∫ z, χ z ∂volume) = 1)
    (bχ : ∃ C, ∀ z, χ z ≤ C)
    {w : Z → ℝ} (mw : Measurable w) (pw : ∀ p, 0 ≤ w p) (iw : Integrable w ρ) :
    Integrable (fun z ↦ ∫ p, χ (z-y p) * w p ∂ρ) volume ∧
      (∫ z, ∫ p, χ (z-y p) * w p ∂ρ ∂volume) = ∫ p, w p ∂ρ := by
  let F (z : Y) (p : Z) := χ (z-y p) * w p
  have mF : Measurable (Function.uncurry F) :=
    (mχ.comp (measurable_fst.sub (my.comp measurable_snd))).mul (mw.comp measurable_snd)
  have mFz (z) : Measurable (F z) :=
    (mχ.comp (measurable_const.sub my)).mul mw
  have pF (z p) : 0 ≤ F z p := mul_nonneg (pχ _) (pw _)
  have iF (z) : Integrable (F z) ρ := by
    obtain ⟨C,hC⟩ := bχ
    apply iw.bdd_mul (mχ.comp (measurable_const.sub my)).aestronglyMeasurable
    refine ⟨C, fun p ↦ ?_⟩
    change ‖χ (z-y p)‖ ≤ C
    simpa only [Real.norm_of_nonneg (pχ _)] using hC (z-y p)
  have nχ' : (∫⁻ z, ENNReal.ofReal (χ z) ∂volume) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal iχ (ae_of_all _ pχ), nχ, ENNReal.ofReal_one]
  have H0 := spatial_regularizer_lintegral ρ y my _ mχ.ennreal_ofReal nχ'
    (fun p ↦ ENNReal.ofReal (w p)) mw.ennreal_ofReal
  have Int (z) : ENNReal.ofReal (∫ p, F z p ∂ρ) =
      ∫⁻ p, ENNReal.ofReal (χ (z-y p)) * ENNReal.ofReal (w p) ∂ρ := by
    rw [ofReal_integral_eq_lintegral_ofReal (iF z) (ae_of_all _ (pF z))]
    apply lintegral_congr
    intro p
    exact ENNReal.ofReal_mul (pχ _)
  have hMeas : Measurable (fun z ↦ ∫ p, F z p ∂ρ) := mF.stronglyMeasurable.integral_prod_right'.measurable
  have normInt : (∫⁻ z, ENNReal.ofReal (∫ p, F z p ∂ρ) ∂volume) =
      ENNReal.ofReal (∫ p, w p ∂ρ) := by
    simp_rw [Int]
    rw [H0, ← ofReal_integral_eq_lintegral_ofReal iw (ae_of_all _ pw)]
  have pn : 0 ≤ᵐ[(volume : Measure Y)] (fun z ↦ ∫ p, F z p ∂ρ) :=
    ae_of_all _ (fun z ↦ integral_nonneg (pF z))
  refine ⟨⟨hMeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal pn).mpr (?_)⟩,?_⟩
  · rw [normInt]
    exact ENNReal.ofReal_lt_top
  · change (∫ z, ∫ p, F z p ∂ρ ∂volume) = _
    rw [integral_eq_lintegral_of_nonneg_ae pn hMeas.aestronglyMeasurable, normInt,
      ENNReal.toReal_ofReal (integral_nonneg pw)]

#print axioms spatial_regularizer_integral
end
end WassersteinHarmonicMapUniqueness
