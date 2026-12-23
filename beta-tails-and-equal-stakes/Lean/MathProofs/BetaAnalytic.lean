import MathProofs.BetaTails
import Mathlib.Probability.Moments.MGFAnalytic

/-! Real analyticity in concentration of the original fixed-mean beta CDF. -/
namespace BetaTails
open Set MeasureTheory ProbabilityTheory
noncomputable section

def betaLogWeight (a b x : ℝ) := a*Real.log x + b*Real.log (1-x)

def betaReferenceMeasure (a b c x : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 x)).withDensity
    (fun y => ENNReal.ofReal (betaKernel (c*a) (c*b) y))

theorem betaKernel_tilt_factor {a b c t y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    betaKernel (c*a) (c*b) y * Real.exp (t*betaLogWeight a b y) =
      betaKernel ((c+t)*a) ((c+t)*b) y := by
  have h₁ : 0 < y := hy.1
  have h₂ := sub_pos.mpr hy.2
  unfold betaKernel betaLogWeight
  simp only [Real.rpow_def_of_pos h₁,Real.rpow_def_of_pos h₂,← Real.exp_add]
  congr 1
  ring

theorem betaKernel_integrable_restrict {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ≤ 1) :
    IntegrableOn (betaKernel a b) (Ioo 0 x) :=
  (betaKernel_integrable ha hb).1.mono_set (fun _ hy => ⟨hy.1,hy.2.le.trans hx⟩)

theorem beta_reference_mgf_eq {a b c x : ℝ} (hx : x ≤ 1) (t : ℝ) :
    mgf (betaLogWeight a b) (betaReferenceMeasure a b c x) t =
      ∫ y in Ioo (0:ℝ) x, betaKernel ((c+t)*a) ((c+t)*b) y := by
  have hm : Measurable (betaKernel (c*a) (c*b)) := by unfold betaKernel; fun_prop
  have hf : ∀ᵐ y ∂(volume.restrict (Ioo (0:ℝ) x)), y ∈ Ioo (0:ℝ) x :=
    ae_restrict_mem measurableSet_Ioo
  unfold mgf betaReferenceMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_le hx⟩
  have hn : 0 ≤ betaKernel (c*a) (c*b) y :=
    mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hy'.2.le) _)
  rw [ENNReal.toReal_ofReal hn,smul_eq_mul]
  exact betaKernel_tilt_factor hy'

theorem beta_reference_has_exp {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ≤ 1)
    {t : ℝ} (ht : 0 < c+t) :
    t ∈ integrableExpSet (betaLogWeight a b) (betaReferenceMeasure a b c x) := by
  have hm : Measurable (betaKernel (c*a) (c*b)) := by unfold betaKernel; fun_prop
  have hf : ∀ᵐ y ∂(volume.restrict (Ioo (0:ℝ) x)), y ∈ Ioo (0:ℝ) x :=
    ae_restrict_mem measurableSet_Ioo
  change Integrable (fun y => Real.exp (t*betaLogWeight a b y)) (betaReferenceMeasure a b c x)
  unfold betaReferenceMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine (betaKernel_integrable_restrict (mul_pos ht ha) (mul_pos ht hb) hx).congr ?_
  filter_upwards [hf] with y hy
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_le hx⟩
  have hn : 0 ≤ betaKernel (c*a) (c*b) y :=
    mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hy'.2.le) _)
  rw [ENNReal.toReal_ofReal hn,smul_eq_mul]
  exact (betaKernel_tilt_factor hy').symm

theorem beta_interval_mass_analytic {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    AnalyticOnNhd ℝ (fun k => ∫ y in (0:ℝ)..x, betaKernel (k*a) (k*b) y) (Ioi 0) := by
  intro k hk
  have hk' : 0 < k := hk
  let c := k/2
  let f := mgf (betaLogWeight a b) (betaReferenceMeasure a b c x)
  have hsub : Ioi (-c) ⊆ integrableExpSet (betaLogWeight a b)
      (betaReferenceMeasure a b c x) :=
    fun t ht => beta_reference_has_exp ha hb hx₁ (by linarith [show -c < t from ht])
  have hM : AnalyticAt ℝ f (k-c) := by
    apply analyticAt_mgf
    apply interior_mono hsub
    rw [isOpen_Ioi.interior_eq]
    exact show -c < k-c by linarith
  have hA : AnalyticAt ℝ (fun y : ℝ => y-c) k := analyticAt_id.sub analyticAt_const
  have H : AnalyticAt ℝ (f ∘ fun y : ℝ => y-c) k := AnalyticAt.comp (f := fun y : ℝ => y-c) (x := k) hM hA
  have he : (f ∘ fun y : ℝ => y-c) =
      (fun k => ∫ y in (0:ℝ)..x, betaKernel (k*a) (k*b) y) := by
    funext z
    simp only [Function.comp_apply,f,beta_reference_mgf_eq hx₁, add_sub_cancel,
      intervalIntegral.integral_of_le hx,integral_Ioc_eq_integral_Ioo]
  rwa [he] at H

theorem fixedMeanCDF_analytic {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) : AnalyticOnNhd ℝ (fixedMeanCDF a b x) (Ioi 0) := by
  intro k hk
  exact (beta_interval_mass_analytic ha hb hx hx₁ k hk).div
    (beta_interval_mass_analytic ha hb zero_le_one le_rfl k hk)
    (betaNormalizer_pos (mul_pos hk ha) (mul_pos hk hb)).ne'

#print axioms beta_interval_mass_analytic
#print axioms fixedMeanCDF_analytic
end
end BetaTails
