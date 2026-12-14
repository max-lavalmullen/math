import MathProofs.SequentialCompactRiskLimit
import MathProofs.SequentialRobustLearning
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

private abbrev dates : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

def jointGaussianLoss (d : Forecast) (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussianMarginal a p.1 p.2 * (gaussianOracle a p.1 p.2 - d p.1 p.2)^2

theorem continuous_jointGaussianMarginal :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ gaussianMarginal p.1 p.2.1 p.2.2) := by
  unfold gaussianMarginal phi
  fun_prop

theorem continuous_jointGaussianOracle :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ gaussianOracle p.1 p.2.1 p.2.2) := by
  unfold gaussianOracle
  have h := continuous_tanh_real
  fun_prop

theorem measurable_jointGaussianLoss {d : Forecast} (hd : Measurable (Function.uncurry d)) :
    Measurable (Function.uncurry (jointGaussianLoss d)) := by
  exact continuous_jointGaussianMarginal.measurable.mul
    ((continuous_jointGaussianOracle.measurable.sub (hd.comp measurable_snd)).pow_const 2)

theorem measurable_gaussianBayes_uncurry (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (Function.uncurry (gaussianBayes μ)) := by
  have hm := continuous_jointGaussianMarginal.stronglyMeasurable.integral_prod_left'
    (μ := μ)
  have hmo := (continuous_jointGaussianMarginal.mul
    continuous_jointGaussianOracle).stronglyMeasurable.integral_prod_left' (μ := μ)
  exact hmo.measurable.div hm.measurable

theorem jointGaussianLoss_bounds {d : Forecast} (hd : ForecastAdmissible d)
    (a : ℝ) (p : ℝ × ℝ) :
    jointGaussianLoss d a p ∈ Icc 0 (gaussianMarginal a p.1 p.2) := by
  have hm := (gaussianMarginal_pos a p.1 p.2).le
  have hl : -1 ≤ gaussianOracle a p.1 p.2 - d p.1 p.2 := by
    linarith [(gaussianOracle_bounded a p.1 p.2).1, (hd.2 p.1 p.2).2]
  have hr : gaussianOracle a p.1 p.2 - d p.1 p.2 ≤ 1 := by
    linarith [(gaussianOracle_bounded a p.1 p.2).2, (hd.2 p.1 p.2).1]
  have hq : (gaussianOracle a p.1 p.2 - d p.1 p.2)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ 1+(gaussianOracle a p.1 p.2-d p.1 p.2) by linarith)]
  exact ⟨mul_nonneg hm (sq_nonneg _), by
    simpa [jointGaussianLoss] using mul_le_mul_of_nonneg_left hq hm⟩

private theorem ae_date_nonneg : ∀ᵐ s ∂dates, 0 ≤ s :=
  (ae_restrict_iff' measurableSet_Ioc).mpr
    (ae_of_all _ fun _ h ↦ (show (_ : ℝ) ∈ Ioc (0:ℝ) 1 from h).1.le)

theorem integrable_jointGaussianMarginal (a : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ gaussianMarginal a p.1 p.2) (dates.prod volume) := by
  have hm := (continuous_jointGaussianMarginal.comp ((continuous_const (y := a)).prodMk continuous_id)).measurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_date_nonneg.mono (fun s hs ↦ gaussianMarginal_integrable a s hs)
  · refine (integrable_const (1:ℝ)).congr ?_
    filter_upwards [ae_date_nonneg] with s hs
    change 1 = ∫ z, ‖gaussianMarginal a s z‖
    simp_rw [Real.norm_eq_abs, fun z ↦ abs_of_pos (gaussianMarginal_pos a s z)]
    exact (gaussianMarginal_integral a s hs).symm

theorem integral_jointGaussianMarginal (a : ℝ) :
    (∫ p : ℝ × ℝ, gaussianMarginal a p.1 p.2 ∂dates.prod volume) = 1 := by
  rw [integral_prod _ (integrable_jointGaussianMarginal a)]
  calc
    _ = ∫ _s, (1:ℝ) ∂dates := integral_congr_ae <|
      ae_date_nonneg.mono (fun s hs ↦ gaussianMarginal_integral a s hs)
    _ = 1 := by simp [dates]

theorem integrable_jointGaussianLoss_slice {d : Forecast} (hd : ForecastAdmissible d)
    (a : ℝ) : Integrable (jointGaussianLoss d a) (dates.prod volume) :=
  (integrable_jointGaussianMarginal a).mono'
    ((measurable_jointGaussianLoss hd.1).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (jointGaussianLoss_bounds hd a p).1]
      exact (jointGaussianLoss_bounds hd a p).2)

theorem gaussianRisk_eq_jointIntegral {d : Forecast} (hd : ForecastAdmissible d)
    (a : ℝ) : gaussianRisk a d = ∫ p, jointGaussianLoss d a p ∂dates.prod volume := by
  rw [integral_prod _ (integrable_jointGaussianLoss_slice hd a)]
  simp [gaussianRisk, jointGaussianLoss, dates, intervalIntegral.integral_of_le zero_le_one]

theorem integrable_jointGaussianLoss (μ : Measure ℝ) [IsFiniteMeasure μ]
    {d : Forecast} (hd : ForecastAdmissible d) :
    Integrable (Function.uncurry (jointGaussianLoss d)) (μ.prod (dates.prod volume)) := by
  have hm := (measurable_jointGaussianLoss hd.1).aestronglyMeasurable (μ := μ.prod (dates.prod volume))
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ (integrable_jointGaussianLoss_slice hd), ?_⟩
  refine (integrable_const (1:ℝ)).mono' hm.norm.integral_prod_right' ?_
  exact ae_of_all _ fun a ↦ by
    have hE : (∫ p, ‖jointGaussianLoss d a p‖ ∂dates.prod volume) = gaussianRisk a d := by
      rw [gaussianRisk_eq_jointIntegral hd a]
      exact integral_congr_ae <| ae_of_all _ fun p ↦ by
        change ‖jointGaussianLoss d a p‖ = jointGaussianLoss d a p
        rw [Real.norm_eq_abs, abs_of_nonneg (jointGaussianLoss_bounds hd a p).1]
    change ‖∫ p, ‖jointGaussianLoss d a p‖ ∂dates.prod volume‖ ≤ 1
    rw [hE, Real.norm_eq_abs, abs_of_nonneg (gaussianRisk_bounded a d hd.2).1]
    exact (gaussianRisk_bounded a d hd.2).2

theorem gaussianRisk_integral_swap (μ : Measure ℝ) [IsFiniteMeasure μ]
    {d : Forecast} (hd : ForecastAdmissible d) :
    (∫ a, gaussianRisk a d ∂μ) =
      ∫ p, ∫ a, jointGaussianLoss d a p ∂μ ∂dates.prod volume := by
  simp_rw [gaussianRisk_eq_jointIntegral hd]
  exact integral_integral_swap (integrable_jointGaussianLoss μ hd)

theorem integrable_gaussianRisk_of_admissible (μ : Measure ℝ) [IsFiniteMeasure μ]
    {d : Forecast} (hd : ForecastAdmissible d) :
    Integrable (fun a ↦ gaussianRisk a d) μ := by
  simp_rw [gaussianRisk_eq_jointIntegral hd]
  exact (integrable_jointGaussianLoss μ hd).integral_prod_left

theorem gaussianMarginal_integrable_prior (μ : Measure ℝ) [IsFiniteMeasure μ]
    (s z : ℝ) (hs : 0 ≤ s) : Integrable (fun a ↦ gaussianMarginal a s z) μ := by
  have hmap : Continuous (fun a : ℝ ↦ (a,(s,z))) := continuous_id.prodMk continuous_const
  have hm : Measurable (fun a ↦ gaussianMarginal a s z) :=
    (continuous_jointGaussianMarginal.comp hmap).measurable
  refine (integrable_const ((Real.sqrt (2 * Real.pi))⁻¹)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (gaussianMarginal_pos a s z),
    gaussianMarginal_eq_mixture a s z hs]
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
  have h := inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))
  have e (x : ℝ) : Real.exp (-(z-x)^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  linarith [mul_le_mul_of_nonneg_left (e (a*Real.sqrt s)) h,
    mul_le_mul_of_nonneg_left (e (-(a*Real.sqrt s))) h]

private theorem oracleMoment_integrable (μ : Measure ℝ) (s z : ℝ)
    (hm : Integrable (fun a ↦ gaussianMarginal a s z) μ) :
    Integrable (fun a ↦ gaussianMarginal a s z * gaussianOracle a s z) μ := by
  have hmap : Continuous (fun a : ℝ ↦ (a,(s,z))) := continuous_id.prodMk continuous_const
  have hmo : Measurable (fun a ↦ gaussianMarginal a s z * gaussianOracle a s z) :=
    ((continuous_jointGaussianMarginal.mul continuous_jointGaussianOracle).comp hmap).measurable
  refine hm.mono' hmo.aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianMarginal_pos a s z)]
  have hb := gaussianOracle_bounded a s z
  calc
    _ ≤ gaussianMarginal a s z * 1 := mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩) (gaussianMarginal_pos a s z).le
    _ = _ := mul_one _

theorem gaussianBayes_admissible (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ForecastAdmissible (gaussianBayes μ) := by
  refine ⟨measurable_gaussianBayes_uncurry μ, fun s z ↦ ?_⟩
  let m := fun a ↦ gaussianMarginal a s z
  by_cases hm : Integrable m μ
  · let y := fun a ↦ gaussianOracle a s z
    have hy := oracleMoment_integrable μ s z hm
    have hpos : 0 < ∫ a, m a ∂μ := by
      apply (integral_pos_iff_support_of_nonneg (fun a ↦ (gaussianMarginal_pos a s z).le) hm).mpr
      have hsu : Function.support m = univ := eq_univ_of_forall fun a ↦ (gaussianMarginal_pos a s z).ne'
      change 0 < μ (Function.support m)
      simp [hsu]
    change -(1:ℝ)/2 ≤ (∫ a, m a*y a ∂μ)/(∫ a, m a ∂μ) ∧
      (∫ a, m a*y a ∂μ)/(∫ a, m a ∂μ) ≤ 1/2
    constructor
    · apply (le_div_iff₀ hpos).2
      rw [← integral_const_mul]
      exact integral_mono (hm.const_mul _) hy fun a ↦
        mul_le_mul_of_nonneg_right (gaussianOracle_bounded a s z).1 (gaussianMarginal_pos a s z).le |>.trans_eq (mul_comm _ _)
    · apply (div_le_iff₀ hpos).2
      rw [← integral_const_mul]
      exact integral_mono hy (hm.const_mul _) fun a ↦ by
        rw [mul_comm (1/2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (gaussianOracle_bounded a s z).2 (gaussianMarginal_pos a s z).le
  · have hz : (∫ a, gaussianMarginal a s z ∂μ) = 0 := integral_undef hm
    simp [gaussianBayes, hz]
    norm_num

theorem gaussian_prior_square_decomposition (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {d : Forecast} (hd : ForecastAdmissible d) (s z : ℝ) (hs : 0 ≤ s) :
    (∫ a, jointGaussianLoss d a (s,z) ∂μ) =
      (∫ a, jointGaussianLoss (gaussianBayes μ) a (s,z) ∂μ) +
      (∫ a, gaussianMarginal a s z ∂μ) * (gaussianBayes μ s z - d s z)^2 := by
  let m := fun a ↦ gaussianMarginal a s z
  let y := fun a ↦ gaussianOracle a s z
  let B := gaussianBayes μ s z
  let D := d s z
  obtain hm := gaussianMarginal_integrable_prior μ s z hs
  obtain hmy := oracleMoment_integrable μ s z hm
  have hpos : 0 < ∫ a, m a ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun a ↦ (gaussianMarginal_pos a s z).le) hm).mpr
    have hsu : Function.support m = univ := eq_univ_of_forall fun a ↦ (gaussianMarginal_pos a s z).ne'
    change 0 < μ (Function.support m)
    simp [hsu]
  have hcenter : (∫ a, m a*y a ∂μ) = B * (∫ a, m a ∂μ) :=
    ((div_eq_iff hpos.ne').mp (show (∫ a, m a*y a ∂μ)/(∫ a, m a ∂μ) = B from rfl))
  have hB : Integrable (fun a ↦ jointGaussianLoss (gaussianBayes μ) a (s,z)) μ := by
    refine hm.mono' ((measurable_jointGaussianLoss (gaussianBayes_admissible μ).1).comp
      (measurable_id.prodMk (measurable_const (a := (s,z))))).aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
    have h := jointGaussianLoss_bounds (gaussianBayes_admissible μ) a (s,z)
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hpoint (a : ℝ) :
      jointGaussianLoss d a (s,z) =
        jointGaussianLoss (gaussianBayes μ) a (s,z) +
        ((2*(B-D)) * (m a * y a - B*m a) + (B-D)^2*m a) := by
    change m a * (y a-D)^2 = m a*(y a-B)^2 +
      ((2*(B-D)) * (m a * y a - B*m a) + (B-D)^2*m a)
    ring
  have hm' : Integrable m μ := hm
  have hmy' : Integrable (fun a ↦ m a * y a) μ := hmy
  have hi : Integrable (fun a ↦ m a*y a-B*m a) μ := hmy'.sub (hm'.const_mul B)
  have hj : Integrable (fun a ↦ 2*(B-D)*(m a*y a-B*m a)) μ := hi.const_mul _
  have hk : Integrable (fun a ↦ (B-D)^2*m a) μ := hm'.const_mul _
  have hc : (∫ a, (m a*y a-B*m a) ∂μ) = 0 := by
    rw [integral_sub hmy' (hm'.const_mul B), integral_const_mul, hcenter, sub_self]
  calc
    _ = ∫ a, (jointGaussianLoss (gaussianBayes μ) a (s,z) +
        (2*(B-D)*(m a*y a-B*m a) + (B-D)^2*m a)) ∂μ :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = _ := by
      have hsplit := integral_add hB (hj.add hk)
      simp only [Pi.add_apply] at hsplit
      rw [hsplit, integral_add hj hk, integral_const_mul, hc,
        mul_zero, zero_add, integral_const_mul]
      change _ + (B-D)^2*(∫ a, m a ∂μ) = _ + (∫ a, m a ∂μ)*(B-D)^2
      rw [mul_comm ((B-D)^2)]

theorem gaussianBayesValue_le_risk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {d : Forecast} (hd : ForecastAdmissible d) :
    gaussianBayesValue μ ≤ ∫ a, gaussianRisk a d ∂μ := by
  unfold gaussianBayesValue
  rw [gaussianRisk_integral_swap μ (gaussianBayes_admissible μ),
    gaussianRisk_integral_swap μ hd]
  apply integral_mono_ae (integrable_jointGaussianLoss μ (gaussianBayes_admissible μ)).integral_prod_right
    (integrable_jointGaussianLoss μ hd).integral_prod_right
  have hs : ∀ᵐ p ∂dates.prod (volume : Measure ℝ), 0 ≤ p.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).mpr
      (ae_date_nonneg.mono (fun _ hp ↦ ae_of_all _ (fun _ ↦ hp)))
  filter_upwards [hs] with p hp
  rcases p with ⟨s,z⟩
  change (∫ a, jointGaussianLoss (gaussianBayes μ) a (s,z) ∂μ) ≤
    (∫ a, jointGaussianLoss d a (s,z) ∂μ)
  rw [gaussian_prior_square_decomposition μ hd s z hp]
  exact le_add_of_nonneg_right (mul_nonneg (integral_nonneg (fun a ↦ (gaussianMarginal_pos a s z).le)) (sq_nonneg _))

#print axioms gaussianBayes_admissible
#print axioms gaussianRisk_integral_swap
#print axioms gaussian_prior_square_decomposition
#print axioms gaussianBayesValue_le_risk

theorem gaussianBayes_eq_ae_of_integral_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {d : Forecast} (hd : ForecastAdmissible d)
    (he : (∫ a, gaussianRisk a d ∂μ) = gaussianBayesValue μ) :
    ∀ᵐ p ∂dates.prod (volume : Measure ℝ), gaussianBayes μ p.1 p.2 = d p.1 p.2 := by
  let F := fun p ↦ ∫ a, jointGaussianLoss d a p ∂μ
  let G := fun p ↦ ∫ a, jointGaussianLoss (gaussianBayes μ) a p ∂μ
  have hf : Integrable F (dates.prod volume) := (integrable_jointGaussianLoss μ hd).integral_prod_right
  have hg : Integrable G (dates.prod volume) :=
    (integrable_jointGaussianLoss μ (gaussianBayes_admissible μ)).integral_prod_right
  have hz : (∫ p, (F p - G p) ∂dates.prod volume) = 0 := by
    rw [integral_sub hf hg, ← gaussianRisk_integral_swap μ hd,
      ← gaussianRisk_integral_swap μ (gaussianBayes_admissible μ), he]
    exact sub_self _
  have hs : ∀ᵐ p ∂dates.prod (volume : Measure ℝ), 0 ≤ p.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).mpr
      (ae_date_nonneg.mono (fun _ hp ↦ ae_of_all _ (fun _ ↦ hp)))
  have hpoint (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
      F p - G p = (∫ a, gaussianMarginal a p.1 p.2 ∂μ) *
        (gaussianBayes μ p.1 p.2 - d p.1 p.2)^2 := by
    dsimp only [F,G]
    rw [gaussian_prior_square_decomposition μ hd p.1 p.2 hp]
    ring
  have hnn : 0 ≤ᵐ[dates.prod volume] (fun p ↦ F p - G p) :=
    hs.mono (fun p hp ↦ by
      change 0 ≤ F p - G p
      rw [hpoint p hp]
      exact mul_nonneg (integral_nonneg (fun a ↦ (gaussianMarginal_pos a p.1 p.2).le)) (sq_nonneg _))
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn (hf.sub hg)).mp hz
  filter_upwards [hs,hzero] with p hp hzp
  change F p - G p = 0 at hzp
  rw [hpoint p hp] at hzp
  have hM : 0 < ∫ a, gaussianMarginal a p.1 p.2 ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun a ↦ (gaussianMarginal_pos a p.1 p.2).le)
      (gaussianMarginal_integrable_prior μ p.1 p.2 hp)).mpr
    have heq : Function.support (fun a ↦ gaussianMarginal a p.1 p.2) = univ :=
      eq_univ_of_forall (fun a ↦ (gaussianMarginal_pos a p.1 p.2).ne')
    simp [heq]
  have hz2 := (mul_eq_zero.mp hzp).resolve_left hM.ne'
  exact sub_eq_zero.mp (pow_eq_zero hz2)

#print axioms gaussianBayes_eq_ae_of_integral_eq
end
end MathProofs.SequentialRobustLearning
