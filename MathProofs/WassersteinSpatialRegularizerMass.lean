import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The spatial smoothing kernel has exactly unit mass. The same normalization
pushes any nonnegative phase action through the spatial integral without loss. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {q : ℕ}
local notation "Y" => (Fin q → ℝ)

theorem spatial_regularizer_lintegral {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [SFinite ρ] (y : Z → Y) (my : Measurable y)
    (χ : Y → ℝ≥0∞) (mχ : Measurable χ) (nχ : (∫⁻ z, χ z ∂volume) = 1)
    (w : Z → ℝ≥0∞) (mw : Measurable w) :
    (∫⁻ z, ∫⁻ p, χ (z-y p) * w p ∂ρ ∂volume) = ∫⁻ p, w p ∂ρ := by
  have mm : Measurable (fun p : Y × Z ↦ χ (p.1-y p.2) * w p.2) :=
    (mχ.comp (measurable_fst.sub (my.comp measurable_snd))).mul (mw.comp measurable_snd)
  have sw := lintegral_lintegral_swap
    (f := fun (z : Y) (p : Z) ↦ χ (z-y p) * w p)
    (μ := volume) (ν := ρ) mm.aemeasurable
  rw [sw]
  apply lintegral_congr
  intro p
  change (∫⁻ z, χ (z-y p) * w p ∂volume) = w p
  have mχp : Measurable (fun z ↦ χ (z-y p)) := mχ.comp (measurable_id.sub_const _)
  rw [lintegral_mul_const _ mχp,
    lintegral_sub_right_eq_self, nχ, one_mul]

theorem phase_regularizer_lintegral {s t : ℝ}
    (l : Kernel ℝ Y) [IsMarkovKernel l]
    (η : ℝ → ℝ≥0∞) (mη : Measurable η)
    (χ : Y → ℝ≥0∞) (mχ : Measurable χ) (nχ : (∫⁻ z, χ z ∂volume) = 1)
    (A : ℝ × Y → ℝ≥0∞) (mA : Measurable A) :
    let J := (volume : Measure ℝ).restrict (Ioc 0 s)
    (∫⁻ z, ∫⁻ p, χ (z-p.2) * (η (t-p.1) * A p) ∂(J.compProd l) ∂volume) =
      ∫⁻ u, η (t-u) * (∫⁻ y, A (u,y) ∂l u) ∂J := by
  intro J
  have w : Measurable (fun p : ℝ × Y ↦ η (t-p.1) * A p) :=
    (mη.comp (measurable_const.sub measurable_fst)).mul mA
  rw [spatial_regularizer_lintegral (J.compProd l) Prod.snd measurable_snd χ mχ nχ _ w,
    Measure.lintegral_compProd w]
  refine lintegral_congr fun u ↦ ?_
  change (∫⁻ y, η (t-u) * A (u,y) ∂l u) = _
  have mAu : Measurable (fun y ↦ A (u,y)) := mA.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ mAu]

theorem phase_regularizer_mass {s t : ℝ}
    (l : Kernel ℝ Y) [IsMarkovKernel l]
    (η : ℝ → ℝ≥0∞) (mη : Measurable η)
    (nη : (∫⁻ u in Ioc 0 s, η (t-u) ∂volume) = 1)
    (χ : Y → ℝ≥0∞) (mχ : Measurable χ) (nχ : (∫⁻ z, χ z ∂volume) = 1) :
    (∫⁻ z, ∫⁻ p, χ (z-p.2) * η (t-p.1)
      ∂(((volume : Measure ℝ).restrict (Ioc 0 s)).compProd l) ∂volume) = 1 := by
  simpa only [mul_one, lintegral_const, measure_univ, one_mul, nη] using
    phase_regularizer_lintegral (s:=s) (t:=t) l η mη χ mχ nχ (fun _ ↦ 1) measurable_const

theorem shifted_time_regularizer_mass {s t ε : ℝ}
    (η : ℝ → ℝ≥0∞) (nη : (∫⁻ u, η u ∂volume) = 1)
    (hη : ∀ u ∉ Icc (-ε) ε, η u = 0) (ht0 : ε < t) (hts : t+ε ≤ s) :
    (∫⁻ u in Ioc 0 s, η (t-u) ∂volume) = 1 := by
  rw [← lintegral_indicator measurableSet_Ioc]
  have eqf : (Ioc 0 s).indicator (fun u ↦ η (t-u)) = fun u ↦ η (t-u) := by
    ext u
    by_cases hu : u ∈ Ioc 0 s
    · exact indicator_of_mem hu _
    · rw [indicator_of_notMem hu]
      apply (hη _ ?_).symm
      intro hr
      apply hu
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [eqf, lintegral_sub_left_eq_self, nη]

theorem spatial_regularizer_eq_zero_outside {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) (y : Z → Y) {K B : Set Y} (hy : ∀ᵐ p ∂ρ, y p ∈ K)
    (χ : Y → ℝ≥0∞) (hχ : ∀ w ∉ B, χ w = 0) (a : Z → ℝ≥0∞)
    {z : Y} (hz : z ∉ (fun xy : Y × Y ↦ xy.1+xy.2) '' (K ×ˢ B)) :
    (∫⁻ p, χ (z-y p) * a p ∂ρ) = 0 := by
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [hy] with p hp
  have hxy : z-y p ∉ B := by
    intro hp'
    exact hz ⟨(y p,z-y p),⟨hp,hp'⟩,by change y p + (z-y p) = z; abel⟩
  rw [hχ _ hxy, zero_mul]

#print axioms shifted_time_regularizer_mass
#print axioms spatial_regularizer_eq_zero_outside
#print axioms spatial_regularizer_lintegral
#print axioms phase_regularizer_lintegral
#print axioms phase_regularizer_mass
end
end WassersteinHarmonicMapUniqueness
