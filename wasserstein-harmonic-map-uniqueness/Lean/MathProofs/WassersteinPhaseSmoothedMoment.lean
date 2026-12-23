import MathProofs.WassersteinBalancedLineMeasure
import Mathlib.MeasureTheory.Group.Integral

/-! Exact signed test moments for the actual spatial convolution and
stationary mixture. No approximation or continuity of the kernel is used. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1800000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ × Y)

theorem phase_product_test_moment (ρ : Measure P) [IsFiniteMeasure ρ]
    {η : ℝ → ℝ} (ηc : Continuous η) (ηk : HasCompactSupport η)
    {χ : Y → ℝ} (χc : Continuous χ) (χk : HasCompactSupport χ)
    (χ0 : ∀ z, 0 ≤ χ z) (χn : (∫ z, χ z ∂volume) = 1)
    {f : Y → ℝ} (fc : Continuous f) (fk : HasCompactSupport f) (t : ℝ) :
    (∫ z, f z * phaseProductDensity ρ η χ (t,z) ∂volume) =
    ∫ p, η (t-p.1) * (∫ w, χ w * f (p.2+w) ∂volume) ∂ρ := by
  obtain ⟨B,hB⟩ := compact_fun_uniform_norm_bound fc fk
  obtain ⟨C,hC⟩ := compact_fun_uniform_norm_bound ηc ηk
  let F (z : Y) (p : P) := f z * (η (t-p.1)*χ (z-p.2))
  have mF : Measurable (uncurry F) := (fc.measurable.comp measurable_fst).mul
    ((ηc.measurable.comp (measurable_const.sub (measurable_fst.comp measurable_snd))).mul
      (χc.measurable.comp (measurable_fst.sub (measurable_snd.comp measurable_snd))))
  have iχ := χc.integrable_of_hasCompactSupport χk (μ := volume)
  have J (p : P) : Integrable (fun z ↦ F z p) volume := by
    have I := (iχ.comp_sub_right p.2).bdd_mul
      ((fc.mul continuous_const).aestronglyMeasurable)
      ⟨B*|η (t-p.1)|,fun z ↦ by
        rw [Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_right (hB z) (abs_nonneg _)⟩
    simpa only [F,mul_assoc] using I
  have iF : Integrable (uncurry F) ((volume : Measure Y).prod ρ) := by
    refine (integrable_prod_iff' mF.aestronglyMeasurable).mpr ⟨ae_of_all _ J,?_⟩
    have mm : AEStronglyMeasurable (fun p ↦ ∫ z, ‖F z p‖ ∂(volume : Measure Y)) ρ :=
      mF.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    apply Integrable.of_bound mm (B*C)
    refine ae_of_all _ fun p ↦ ?_
    change ‖∫ z, ‖F z p‖ ∂volume‖ ≤ B*C
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc
      (∫ z, ‖F z p‖ ∂volume) ≤ ∫ z, (B*C)*χ (z-p.2) ∂volume := by
        apply integral_mono (J p).norm ((iχ.comp_sub_right p.2).const_mul _)
        intro z
        simp only [F,norm_mul,Real.norm_eq_abs,abs_of_nonneg (χ0 _),← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hB z) (hC _) (abs_nonneg _) ((abs_nonneg (f z)).trans (hB z))) (χ0 _)
      _ = B*C := by rw [integral_const_mul,integral_sub_right_eq_self,χn,mul_one]
  calc
    _ = ∫ z, ∫ p, F z p ∂ρ ∂volume := by
      apply integral_congr_ae
      refine ae_of_all _ fun z ↦ ?_
      change f z*(∫ p : P, η (t-p.1)*χ (z-p.2) ∂ρ) = ∫ p, F z p ∂ρ
      exact (integral_const_mul _ _).symm
    _ = ∫ p, ∫ z, F z p ∂volume ∂ρ := integral_integral_swap iF
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun p ↦ ?_
      change (∫ z, F z p ∂volume) = η (t-p.1)*(∫ w, χ w*f (p.2+w) ∂volume)
      rw [← integral_add_left_eq_self (fun z ↦ F z p) p.2, ← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun w ↦ ?_
      simp only [F,add_sub_cancel_left]
      ring

#print axioms phase_product_test_moment
end
end WassersteinHarmonicMapUniqueness
