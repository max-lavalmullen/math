import MathProofs.WassersteinWeakTimeConvolution
import MathProofs.WassersteinSpatialFluxConvolution
import MathProofs.WassersteinObservableResidual
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Time and compact spatial convolution turn the weak line equation
into the exact classical density-vs-divergence equation. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1000000
variable {q : ℕ}
local notation "Y" => Coord q

theorem smoothed_line_density_has_flux_divergence
    (s : ℝ) (κ : Kernel ℝ Y) [IsMarkovKernel κ]
    (W : ℝ×Y → Y)
    (iW : Integrable W (((volume : Measure ℝ).restrict (Ioc 0 s)).compProd κ))
    {χ : Y → ℝ} (χs : ContDiff ℝ 1 χ) (χc : HasCompactSupport χ)
    {η : ℝ → ℝ} (ηs : ContDiff ℝ 1 η) (ηc : HasCompactSupport η)
    (x : Y) (t : ℝ) (h0 : η t = 0) (h1 : η (t-s) = 0)
    (weak : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ 0 = 0 → ψ s = 0 →
      (∫ u in Ioc 0 s, (∫ y, χ (x-y) ∂κ u)*deriv ψ u) =
      -(∫ u in Ioc 0 s,
        (∫ y, fderiv ℝ (fun r : Y ↦ χ (x-r)) y (W (u,y)) ∂κ u)*ψ u)) :
    let ρ := ((volume : Measure ℝ).restrict (Ioc 0 s)).compProd κ
    let Wt (p : ℝ×Y) := η (t-p.1) • W p
    HasDerivAt (fun r ↦ ∫ u in Ioc 0 s, η (r-u)*(∫ y,χ (x-y) ∂κ u))
      (-(∑ j : Fin q, deriv (fun τ : ℝ ↦
        ∫ p, χ (x+τ • (Pi.single j 1 : Y)-p.2)*Wt p j ∂ρ) 0)) t := by
  let R := (volume : Measure ℝ).restrict (Ioc 0 s)
  let ρ := R.compProd κ
  let Wt (p : ℝ×Y) := η (t-p.1) • W p
  let f (y : Y) := χ (x-y)
  let F (u : ℝ) := ∫ y, fderiv ℝ f y (W (u,y)) ∂κ u
  have fs : ContDiff ℝ 1 f := χs.comp (contDiff_const.sub contDiff_id)
  have fc : HasCompactSupport f := χc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨L,hL⟩ := ηs.continuous.bounded_above_of_compact_support ηc
  have iWt : Integrable Wt ρ := by
    apply (iW.norm.const_mul (max L 0)).mono'
    · exact ((ηs.continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable.smul
        iW.aestronglyMeasurable)
    · exact ae_of_all _ fun p ↦ by
        change ‖η (t-p.1) • W p‖ ≤ (max L 0)*‖W p‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right ((hL _).trans (le_max_left _ _)) (norm_nonneg _)
  have iM : IntegrableOn (fun u ↦ ∫ y, χ (x-y) ∂κ u) (Ioc 0 s) := by
    letI : IsFiniteMeasure R := ⟨by
      change ((volume : Measure ℝ).restrict (Ioc 0 s)) univ < ⊤
      rw [Measure.restrict_apply_univ]
      have sub : Ioc (0:ℝ) s ⊆ Icc 0 s := fun _ h ↦ ⟨h.1.le,h.2⟩
      exact (measure_mono sub).trans_lt isCompact_Icc.measure_lt_top⟩
    obtain ⟨C,hC⟩ := χs.continuous.bounded_above_of_compact_support χc
    have mχ : StronglyMeasurable (fun p : ℝ×Y ↦ χ (x-p.2)) :=
      (χs.continuous.measurable.comp (measurable_const.sub measurable_snd)).stronglyMeasurable
    have m := StronglyMeasurable.integral_kernel_prod_right (κ:=κ)
      (f:=fun (_ : ℝ) y ↦ χ (x-y)) mχ
    apply Integrable.of_bound m.aestronglyMeasurable C
    exact ae_of_all _ (fun u ↦ by
      have H := norm_integral_le_of_norm_le_const (μ:=κ u) (f:=fun y ↦ χ (x-y))
        (ae_of_all _ fun y ↦ hC (x-y))
      simpa [measureReal_def] using H)
  have D := smoothed_time_moment_derivative iM weak ηs ηc h0 h1
  have J : (∫ p, fderiv ℝ f p.2 (Wt p) ∂ρ) = ∫ u in Ioc 0 s, η (t-u)*F u := by
    rw [Measure.integral_compProd (observable_flux_integrable_of_action iWt fs fc)]
    simp only [Wt, map_smul,smul_eq_mul,integral_const_mul,F] <;> rfl
  have S := spatial_flux_divergence_matches_reversed_test iWt χs χc x
  change (∫ p, fderiv ℝ f p.2 (Wt p) ∂ρ) = _ at S
  rw [J] at S
  exact D.congr_deriv S

#print axioms smoothed_line_density_has_flux_divergence
end
end WassersteinHarmonicMapUniqueness
