import MathProofs.WassersteinTimeAverageAction
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The time weight of the actual phase law agrees with the translated
zero extension of the time-fiber action, not with a truncated convolution. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => (Fin q → ℝ)
private abbrev phaseTimeMeasure (s : ℝ) : Measure ℝ := volume.restrict (Ioc 0 s)

theorem phase_time_regularizer_identity {s t : ℝ} (l : Kernel ℝ Y) [IsMarkovKernel l]
    {A : ℝ × Y → ℝ} (_mA : Measurable A) (iA : Integrable A ((phaseTimeMeasure s).compProd l))
    {η : ℝ → ℝ} (mη : Measurable η) (pη : ∀ u, 0 ≤ η u)
    (bη : ∃ C, ∀ u, η u ≤ C) :
    (∫ p, η (t-p.1) * A p ∂((phaseTimeMeasure s).compProd l)) =
      ∫ u, (Ioc 0 s).indicator (fun v ↦ ∫ y, A (v,y) ∂l v) (t-u)
        ∂(volume.withDensity fun u ↦ ENNReal.ofReal (η u)) := by
  let F (u : ℝ) := ∫ y, A (u,y) ∂l u
  let F₀ := (Ioc 0 s).indicator F
  obtain ⟨C,hC⟩ := bη
  have pmeas : Measurable (fun p : ℝ × Y ↦ η (t-p.1)) :=
    mη.comp (measurable_const.sub measurable_fst)
  have ip : Integrable (fun p : ℝ × Y ↦ η (t-p.1) * A p) ((phaseTimeMeasure s).compProd l) :=
    iA.bdd_mul pmeas.aestronglyMeasurable
      ⟨C,fun p ↦ by simpa only [Real.norm_of_nonneg (pη _)] using hC (t-p.1)⟩
  have hp : (∫ u, ∫ y, η (t-(u,y).1) * A (u,y) ∂l u ∂(phaseTimeMeasure s)) =
      (∫ u, η (t-u) * F u ∂(phaseTimeMeasure s)) := by
    apply integral_congr_ae
    refine ae_of_all _ fun u ↦ ?_
    change (∫ y, η (t-u) * A (u,y) ∂l u) = η (t-u) * F u
    exact integral_const_mul _ _
  have H0 : (∫ u, η (t-u) * F u ∂(phaseTimeMeasure s)) = ∫ u, η (t-u) * F₀ u := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ Ioc 0 s <;> simp [F₀,hu]
  have H1 : (∫ u, η (t-u) * F₀ u) = ∫ u, η u * F₀ (t-u) := by
    have eq := integral_sub_left_eq_self (fun u ↦ η u * F₀ (t-u)) volume t
    simpa only [sub_sub_cancel] using eq
  rw [Measure.integral_compProd ip, hp, H0, H1,
    integral_withDensity_eq_integral_toReal_smul mη.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [F₀,F,ENNReal.toReal_ofReal (pη _),smul_eq_mul]

theorem phase_time_regularizer_bound {s a b ε : ℝ} (hab : a ≤ b)
    (l : Kernel ℝ Y) [IsMarkovKernel l]
    {A : ℝ × Y → ℝ} (mA : Measurable A) (pA : ∀ p, 0 ≤ A p)
    (iA : Integrable A ((phaseTimeMeasure s).compProd l))
    {η : ℝ → ℝ} (mη : Measurable η) (pη : ∀ u, 0 ≤ η u)
    (bη : ∃ C, ∀ u, η u ≤ C) (iη : Integrable η volume)
    (nη : (∫ u, η u ∂volume) = 1) (sη : ∀ u ∉ Icc (-ε) ε, η u = 0) :
    (∫ t in Ioc a b, ∫ p, η (t-p.1) * A p ∂((phaseTimeMeasure s).compProd l)) ≤
      ∫ t in Ioc (a-ε) (b+ε),
        (Ioc 0 s).indicator (fun u ↦ ∫ y, A (u,y) ∂l u) t := by
  let θ := volume.withDensity (fun u ↦ ENNReal.ofReal (η u))
  let F (u : ℝ) := ∫ y, A (u,y) ∂l u
  let F₀ := (Ioc 0 s).indicator F
  haveI : IsProbabilityMeasure θ := ⟨by
    rw [show θ = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal iη (ae_of_all _ pη), nη, ENNReal.ofReal_one]⟩
  have sθ : ∀ᵐ u ∂θ, u ∈ Icc (-ε) ε := by
    apply (ae_withDensity_iff mη.ennreal_ofReal).mpr
    exact ae_of_all _ fun u hn ↦ by
      by_contra hu
      exact hn (by simp [sη u hu])
  have mF : Measurable F := (mA.stronglyMeasurable.integral_kernel_prod_right' (κ:=l)).measurable
  have mF₀ : Measurable F₀ := mF.indicator measurableSet_Ioc
  have pF₀ (u) : 0 ≤ F₀ u :=
    indicator_nonneg (fun u _ ↦ integral_nonneg (fun y ↦ pA (u,y))) _
  have iF : Integrable F (phaseTimeMeasure s) := by
    have H0 := (Measure.integrable_compProd_iff mA.aestronglyMeasurable).mp iA
    simpa only [Real.norm_of_nonneg (pA _)] using H0.2
  have iF₀ : Integrable F₀ volume := (integrable_indicator_iff measurableSet_Ioc).mpr iF
  simp_rw [phase_time_regularizer_identity l mA iA mη pη bη]
  exact time_average_action_le_expanded θ hab sθ mF₀ pF₀ iF₀

#print axioms phase_time_regularizer_bound
#print axioms phase_time_regularizer_identity
end
end WassersteinHarmonicMapUniqueness
