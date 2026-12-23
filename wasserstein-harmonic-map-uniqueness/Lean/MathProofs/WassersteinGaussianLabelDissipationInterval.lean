import MathProofs.WassersteinGaussianLabelHeatDissipation
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate exact label heat dissipation over any positive time
interval. No assumed continuity of the differentiated integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem realHeatDensity_mass {q : ℕ} (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) :
    Integrable (realHeatDensity μ t) volume ∧ (∫ z,realHeatDensity μ t z) = 1 := by
  rw [show realHeatDensity μ t = _ from funext (realHeatDensity_eq_observation μ ht)]
  exact actualHeatLaw_mass (Real.toNNReal_pos.mpr ht).ne' μ

theorem realHeatDensity_pos {q : ℕ} (μ : Measure (HeatCoord q)) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (z : HeatCoord q) : 0 < realHeatDensity μ t z := by
  rw [realHeatDensity_eq_observation μ ht z]
  exact gaussianMass_positive (Real.toNNReal_pos.mpr ht).ne' μ z

theorem realHeatLabelStatistic_bounds {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) :
    0 ≤ realHeatLabelStatistic μ ν t ∧ realHeatLabelStatistic μ ν t ≤ 1 := by
  let M := equalMixture μ ν
  let h := realHeatLabelRatio μ ν t
  let r := realHeatDensity M t
  have hr (z : HeatCoord q) := realHeatDensity_pos M ht z
  have hq (z : HeatCoord q) : 0 ≤ h z ∧ h z ≤ 1 :=
    realHeatLabelRatio_bound μ ν ht z
  have mH : Measurable h :=
    ((realHeatDensity_measurable μ t).const_mul (1/2:ℝ)).div (realHeatDensity_measurable M t)
  have hb (z : HeatCoord q) : r z*(h z)^2 ≤ r z := by
    have J : (h z)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (hq z).1 (hq z).2 2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left J (hr z).le
  have I : Integrable (fun z ↦ r z*(h z)^2) volume := by
    apply (realHeatDensity_mass M ht).1.mono'
      ((realHeatDensity_measurable M t).mul (mH.pow_const 2)).aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      change |r z*(h z)^2| ≤ r z
      rw [abs_of_nonneg (mul_nonneg (hr z).le (sq_nonneg _))]
      exact hb z
  have eq : realHeatLabelStatistic μ ν t = ∫ z,r z*(h z)^2 := by
    unfold realHeatLabelStatistic
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      dsimp only [r,h,realHeatLabelRatio,M]
      field_simp [show realHeatDensity (equalMixture μ ν) t z ≠ 0 from (hr z).ne']
      ring
  rw [eq]
  exact ⟨integral_nonneg fun z ↦ mul_nonneg (hr z).le (sq_nonneg _),
    (integral_mono I (realHeatDensity_mass M ht).1 hb).trans_eq (realHeatDensity_mass M ht).2⟩

theorem realHeatLabelDissipation_bound {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hM : ∀ᵐ y ∂equalMixture μ ν, heatNormSq y ≤ R)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    0 ≤ realHeatLabelDissipation μ ν t ∧
      realHeatLabelDissipation μ ν t ≤ (q:ℝ)*(Real.sqrt R/a)^2 := by
  let s := Real.toNNReal t
  have ht : 0 < t := ha.trans_le hat
  have hs : s ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  let M := equalMixture μ ν
  let r := realHeatDensity M t
  let k := gaussianHeatObservation (q:=q) s hs
  let l := mixtureLabel μ ν
  let h := observationPredictor k M l
  let H (j : Fin q) (z : HeatCoord q) := deriv (fun u ↦ h (Function.update z j u)) (z j)
  have hEq : realHeatLabelRatio μ ν t = h := funext fun z ↦ realHeatLabelRatio_eq_posterior μ ν ht z
  have mH (j : Fin q) : Measurable (H j) := by
    have ml := measurable_mixtureLabel μ ν
    have eq : H j = fun z ↦ ((observationPredictor k M (fun y ↦ l y * y j) z -
        h z*observationPredictor k M (fun y ↦ y j) z)/(2*(s:ℝ))) :=
      funext fun z ↦ (gaussian_label_posterior_hasDerivAt hs M ml (mixtureLabel_bounds μ ν) hM z j).deriv
    rw [eq]
    exact ((observation_predictor_measurable k M (ml.mul (measurable_pi_apply j))).sub
      ((observation_predictor_measurable k M ml).mul
        (observation_predictor_measurable k M (measurable_pi_apply j)))).div_const _
  have bH (j : Fin q) (z : HeatCoord q) : |H j z| ≤ Real.sqrt R/a := by
    have J := gaussian_label_posterior_gradient_bounded hs M (measurable_mixtureLabel μ ν)
      (mixtureLabel_bounds μ ν) hM j z
    change |H j z| ≤ Real.sqrt R/(s:ℝ) at J
    rw [show (s:ℝ)=t from Real.coe_toNNReal _ ht.le] at J
    exact J.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) ha hat)
  have r0 (z : HeatCoord q) : 0 ≤ r z := (realHeatDensity_pos M ht z).le
  have rI := (realHeatDensity_mass M ht).1
  have bInt (j : Fin q) (z : HeatCoord q) : r z*(H j z)^2 ≤ (Real.sqrt R/a)^2*r z := by
    rw [mul_comm ((Real.sqrt R/a)^2)]
    apply mul_le_mul_of_nonneg_left _ (r0 z)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bH j z) 2
  have I (j : Fin q) : Integrable (fun z ↦ r z*(H j z)^2) volume := by
    apply (rI.const_mul ((Real.sqrt R/a)^2)).mono'
      ((realHeatDensity_measurable M t).mul ((mH j).pow_const 2)).aestronglyMeasurable
    exact Eventually.of_forall fun z ↦ by
      change |r z*(H j z)^2| ≤ _
      rw [abs_of_nonneg (mul_nonneg (r0 z) (sq_nonneg _))]
      exact bInt j z
  rw [realHeatLabelDissipation,hEq]
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ integral_nonneg fun z ↦ mul_nonneg (r0 z) (sq_nonneg _)
  · have hh (j : Fin q) : (∫ z,r z*(H j z)^2) ≤ (Real.sqrt R/a)^2 := by
      refine (integral_mono (I j) (rI.const_mul _) (bInt j)).trans_eq ?_
      rw [integral_const_mul,(realHeatDensity_mass M ht).2,mul_one]
    exact (Finset.sum_le_sum fun j _ ↦ hh j).trans_eq (by simp)

theorem realHeatLabelDissipation_interval {q : ℕ} (μ ν : Measure (HeatCoord q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) (hμ : ∀ᵐ y ∂μ, heatNormSq y ≤ R)
    (hM : ∀ᵐ y ∂equalMixture μ ν, heatNormSq y ≤ R)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (realHeatLabelDissipation μ ν) volume a b ∧
    (∫ t in a..b, realHeatLabelDissipation μ ν t) =
      (realHeatLabelStatistic μ ν a-realHeatLabelStatistic μ ν b)/2 := by
  let K := realHeatLabelDissipation μ ν
  let F := realHeatLabelStatistic μ ν
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt F ((-2:ℝ)*K x) x :=
    realHeatLabelStatistic_heatDissipation μ ν hR hμ hM (ha.trans_le hx.1)
  have ae : K =ᵐ[volume.restrict (Icc a b)] fun x ↦ (-1/2:ℝ)*deriv F x := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc a b))] with x hx
    rw [(hd x hx).deriv]
    ring
  have mK : AEStronglyMeasurable K (volume.restrict (Icc a b)) :=
    ((measurable_deriv F).const_mul (-1/2:ℝ)).aestronglyMeasurable.congr ae.symm
  have hf : Integrable K (volume.restrict (Icc a b)) := by
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    apply (integrable_const ((q:ℝ)*(Real.sqrt R/a)^2)).mono' mK
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet (Icc a b))] with x hx
    obtain ⟨p,v⟩ := realHeatLabelDissipation_bound μ ν hM ha hx.1
    rw [Real.norm_eq_abs,abs_of_nonneg p]
    exact v
  have hi : IntervalIntegrable K volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (IntegrableOn.mono_set hf Ioc_subset_Icc_self)
  have E := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=F) (f':=fun x ↦ (-2:ℝ)*K x)
    (fun x hx ↦ hd x (by rwa [uIcc_of_le hab] at hx)) (hi.const_mul (-2:ℝ))
  rw [intervalIntegral.integral_const_mul] at E
  exact ⟨hi,by linarith⟩

#print axioms realHeatLabelStatistic_bounds
#print axioms realHeatLabelDissipation_interval
end
end WassersteinHarmonicMapUniqueness
