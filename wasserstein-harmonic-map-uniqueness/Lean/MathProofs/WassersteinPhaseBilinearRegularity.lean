import MathProofs.WassersteinFinitePhaseDerivative
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-! Smoothness to all finite orders for convolution against a phase measure
and a fixed integrable weight, with derivatives on the compact test only. -/
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
universe u
variable {E : Type u} {V Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace Z]
variable {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
theorem phase_bilinear_regularizer_continuous (ρ : Measure Z)
    {y : Z → E} (my : Measurable y) {v : Z → V} (iv : Integrable v ρ)
    (L : V →L[ℝ] F →L[ℝ] G) {g : E → F} (hg : Continuous g) (hc : HasCompactSupport g) :
    Continuous (fun x ↦ ∫ p, L (v p) (g (x-y p)) ∂ρ) := by
  obtain ⟨C,hC⟩ := compact_fun_uniform_norm_bound hg hc
  refine continuous_of_dominated (bound := fun p ↦ C * ‖L‖ * ‖v p‖) (fun x ↦ ?_)
    (fun x ↦ ae_of_all _ fun p ↦ ?_) (iv.norm.const_mul _) (ae_of_all _ fun p ↦ ?_)
  · exact L.continuous₂.comp_aestronglyMeasurable (iv.aestronglyMeasurable.prodMk
      (hg.comp_stronglyMeasurable (measurable_const.sub my).stronglyMeasurable).aestronglyMeasurable)
  · calc
      ‖L (v p) (g (x-y p))‖ ≤ ‖L (v p)‖ * ‖g (x-y p)‖ := (L _).le_opNorm _
      _ ≤ (‖L‖ * ‖v p‖) * C :=
        mul_le_mul (L.le_opNorm _) (hC _) (norm_nonneg _) (mul_nonneg (norm_nonneg L) (norm_nonneg (v p)))
      _ = C * ‖L‖ * ‖v p‖ := by ring
  · exact (L (v p)).continuous.comp (hg.comp (continuous_id.sub continuous_const))

theorem phase_bilinear_regularizer_hasFDerivAt (ρ : Measure Z)
    {y : Z → E} (my : Measurable y) {v : Z → V} (iv : Integrable v ρ)
    (L : V →L[ℝ] F →L[ℝ] G) {g : E → F} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x : E) :
    HasFDerivAt (fun u ↦ ∫ p, L (v p) (g (u-y p)) ∂ρ)
      (∫ p, L.precompR E (v p) (fderiv ℝ g (x-y p)) ∂ρ) x := by
  let U (u : E) (p : Z) := L (v p) (g (u-y p))
  let T (u : E) (p : Z) := L.precompR E (v p) (fderiv ℝ g (u-y p))
  have hd : Continuous (fderiv ℝ g) := hg.continuous_fderiv le_rfl
  obtain ⟨C,hC⟩ := compact_fun_uniform_norm_bound hg.continuous hc
  obtain ⟨B,hB⟩ := compact_fun_uniform_norm_bound hd (hc.fderiv ℝ)
  have mu (u) : AEStronglyMeasurable (U u) ρ :=
    L.continuous₂.comp_aestronglyMeasurable (iv.aestronglyMeasurable.prodMk
      (hg.continuous.comp_stronglyMeasurable
        (measurable_const.sub my).stronglyMeasurable).aestronglyMeasurable)
  have mt (u) : AEStronglyMeasurable (T u) ρ :=
    (L.precompR E).continuous₂.comp_aestronglyMeasurable (iv.aestronglyMeasurable.prodMk
      (hd.comp_stronglyMeasurable (measurable_const.sub my).stronglyMeasurable).aestronglyMeasurable)
  have iU : Integrable (U x) ρ := by
    refine (iv.norm.const_mul (C * ‖L‖)).mono' (mu x) (ae_of_all _ fun p ↦ ?_)
    calc
      ‖U x p‖ ≤ ‖L (v p)‖ * ‖g (x-y p)‖ := (L _).le_opNorm _
      _ ≤ (‖L‖ * ‖v p‖) * C :=
        mul_le_mul (L.le_opNorm _) (hC _) (norm_nonneg _) (mul_nonneg (norm_nonneg L) (norm_nonneg (v p)))
      _ = C * ‖L‖ * ‖v p‖ := by ring
  change HasFDerivAt (fun u ↦ ∫ p, U u p ∂ρ) (∫ p, T x p ∂ρ) x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun p ↦ B * ‖L‖ * ‖v p‖) (ε := 1) zero_lt_one
    (Eventually.of_forall mu) iU (mt x) (ae_of_all _ fun p u _ ↦ ?_)
    (iv.norm.const_mul _) (ae_of_all _ fun p u _ ↦ ?_)
  · change ‖(L (v p)).comp (fderiv ℝ g (u-y p))‖ ≤ B * ‖L‖ * ‖v p‖
    calc
      _ ≤ ‖L (v p)‖ * ‖fderiv ℝ g (u-y p)‖ := (L (v p)).opNorm_comp_le _
      _ ≤ (‖L‖ * ‖v p‖) * B :=
        mul_le_mul (L.le_opNorm _) (hB _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg L) (norm_nonneg (v p)))
      _ = B * ‖L‖ * ‖v p‖ := by ring
  · have hu := (hg.differentiable_one (x := u-y p)).hasFDerivAt
    have htr := (hasFDerivAt_id (𝕜:=ℝ) u).sub_const (y p)
    have hd' := (L (v p)).hasFDerivAt.comp u (hu.comp u htr)
    simpa only [U,T,ContinuousLinearMap.comp_id] using hd'

theorem phase_bilinear_regularizer_contDiff_nat (ρ : Measure Z)
    {y : Z → E} (my : Measurable y) {v : Z → V} (iv : Integrable v ρ)
    (n : ℕ) (L : V →L[ℝ] F →L[ℝ] G) {g : E → F}
    (hg : ContDiff ℝ n g) (hc : HasCompactSupport g) :
    ContDiff ℝ n (fun x ↦ ∫ p, L (v p) (g (x-y p)) ∂ρ) := by
  induction n generalizing F G with
  | zero => exact contDiff_zero.mpr (phase_bilinear_regularizer_continuous ρ my iv L hg.continuous hc)
  | succ n ih =>
    have h1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero _))
    have h (x) := phase_bilinear_regularizer_hasFDerivAt ρ my iv L h1 hc x
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x ↦ (h x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x ↦ ∫ p, L (v p) (g (x-y p)) ∂ρ) =
      (fun x ↦ ∫ p, L.precompR E (v p) (fderiv ℝ g (x-y p)) ∂ρ) from funext fun x ↦ (h x).fderiv]
    exact ih (L.precompR E) (hg.fderiv_right (by simp)) (hc.fderiv ℝ)

theorem phase_bilinear_regularizer_contDiff_infty (ρ : Measure Z)
    {y : Z → E} (my : Measurable y) {v : Z → V} (iv : Integrable v ρ)
    (L : V →L[ℝ] F →L[ℝ] G) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun x ↦ ∫ p, L (v p) (g (x-y p)) ∂ρ) :=
  contDiff_infty.mpr fun n ↦
    phase_bilinear_regularizer_contDiff_nat ρ my iv n L (contDiff_infty.mp hg n) hc

#print axioms phase_bilinear_regularizer_continuous
#print axioms phase_bilinear_regularizer_hasFDerivAt
#print axioms phase_bilinear_regularizer_contDiff_nat
#print axioms phase_bilinear_regularizer_contDiff_infty
end
end WassersteinHarmonicMapUniqueness
