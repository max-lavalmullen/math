import MathProofs.WassersteinTraceTVLimit
import Mathlib.Analysis.MeanInequalitiesPow

/-! Power-affinity continuity under actual L¹ approximation, and its exact
application to cell-average Radon–Nikodym densities. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X J : Type*} [MeasurableSpace X] [Fintype J]

theorem lintegral_power_holder {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (ν : Measure X) {f : X → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ x, (f x)^β ∂ν) ≤ (∫⁻ x, f x ∂ν)^β * (ν univ)^(1-β) := by
  let f' : X → ℝ≥0∞ := fun x ↦ (f x)^β
  have hconj := Real.HolderConjugate.inv_one_sub_inv hβ hβ'
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj (hf.pow_const β)
    (g := fun _ ↦ 1) aemeasurable_const
  have he : ∀ x, ((f x)^β) ^ β⁻¹ = f x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hβ.ne', ENNReal.rpow_one]
  simpa only [Pi.mul_apply,mul_one,he,ENNReal.one_rpow,one_div,inv_inv,lintegral_const,one_mul]
    using hh

theorem integrable_power_nonneg {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : Integrable f ν)
    (hn : ∀ x, 0 ≤ f x) : Integrable (fun x ↦ (f x)^β) ν := by
  have H : Integrable (fun x ↦ 1+f x) ν := (integrable_const _).add hf
  refine H.mono (((Real.continuous_rpow_const hβ).measurable.comp_aemeasurable
    hf.aemeasurable).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hn x) β)]
  by_cases hx : f x ≤ 1
  · have hpow := Real.rpow_le_rpow (hn x) hx hβ
    rw [Real.one_rpow] at hpow
    rw [abs_of_nonneg (by linarith [hn x] : 0 ≤ 1+f x)]
    linarith [hn x]
  · have hpow := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hβ'
    rw [Real.rpow_one] at hpow
    rw [abs_of_nonneg (by linarith [hn x] : 0 ≤ 1+f x)]
    linarith

theorem real_integral_power_holder {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : Integrable f ν)
    (hfn : ∀ x, 0 ≤ f x) :
    (∫ x, (f x)^β ∂ν) ≤ (∫ x, f x ∂ν)^β * (ν.real univ)^(1-β) := by
  have hfi := integrable_power_nonneg hβ.le hβ'.le ν hf hfn
  have h₁ := ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hfn)
  have h₂ := ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x ↦ Real.rpow_nonneg (hfn x) _)
  have hl := lintegral_power_holder hβ hβ' ν hf.aemeasurable.ennreal_ofReal
  have he (x : X) : (ENNReal.ofReal (f x))^β = ENNReal.ofReal ((f x)^β) :=
    (ENNReal.ofReal_rpow_of_nonneg (hfn x) hβ.le)
  simp_rw [he] at hl
  rw [← h₁,← h₂] at hl
  have ht := ENNReal.toReal_mono (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hβ.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hβ'.le) (measure_ne_top _ _))).ne hl
  simpa only [ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg hfn),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (hfn x) _),
    ← measureReal_def] using ht

theorem power_difference_le {β a b : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : |a^β-b^β| ≤ |a-b|^β := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm (a^β) (b^β),abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hh := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb hβ hβ'
  rw [sub_add_cancel] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr hab),abs_of_nonneg
    (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hβ))]
  linarith

theorem integrated_power_difference {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (ν : Measure X) [IsFiniteMeasure ν] {f g : X → ℝ} (hf : Integrable f ν)
    (hg : Integrable g ν) (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    |(∫ x, (f x)^β ∂ν)-(∫ x, (g x)^β ∂ν)| ≤
      (∫ x, |f x-g x| ∂ν)^β*(ν.real univ)^(1-β) := by
  rw [← integral_sub (integrable_power_nonneg hβ.le hβ'.le ν hf hfn)
    (integrable_power_nonneg hβ.le hβ'.le ν hg hgn)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hdiff := ((integrable_power_nonneg hβ.le hβ'.le ν hf hfn).sub
      (integrable_power_nonneg hβ.le hβ'.le ν hg hgn)).abs
  exact (integral_mono hdiff (integrable_power_nonneg hβ.le hβ'.le ν
    (hf.sub hg).abs (fun _ ↦ abs_nonneg _))
    (fun x ↦ power_difference_le hβ.le hβ'.le (hfn x) (hgn x))).trans
      (real_integral_power_holder hβ hβ' ν (hf.sub hg).abs (fun _ ↦ abs_nonneg _))

theorem cellAffinityReal_density_integral {β : ℝ} (hβ : 0 < β) (hβ' : β < 1)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (C : Set X) :
    cellAffinityReal β μ ν C = ∫ x in C, (realDensity μ ν x)^β ∂ν := by
  unfold cellAffinityReal cellAffinityMass realDensity
  simp only [ENNReal.toReal_rpow]
  symm
  exact integral_toReal (((Measure.measurable_rnDeriv μ ν).pow_const β).aemeasurable)
    (ae_restrict_of_ae ((Measure.rnDeriv_lt_top μ ν).mono fun _ h ↦
      ENNReal.rpow_lt_top_of_nonneg hβ.le h.ne))

#print axioms integrated_power_difference
#print axioms cellAffinityReal_density_integral

end
end WassersteinHarmonicMapUniqueness
