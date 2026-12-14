import MathProofs.SequentialGaussianStateTail
import MathProofs.SequentialGaussianTerminalScaling

/-! A time-independent Gaussian rule cannot achieve the two-contact
sequential Bayes value, whether or not it was optimized at any one date. -/
open scoped Topology
open Set Filter MeasureTheory
set_option maxHeartbeats 650000
namespace MathProofs.SequentialRobustLearning
noncomputable section

def weightedSqDate (a : ℝ) (f g : Forecast) (s : ℝ) : ℝ :=
  ∫ z, gaussianMarginal a s z * (f s z-g s z)^2

private theorem marginal_measurable (a : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianMarginal a p.1 p.2) := by
  unfold gaussianMarginal phi
  fun_prop

theorem weightedSq_row (a s : ℝ) (hs : 0 ≤ s) {f g : Forecast}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hF : ∀ s z, f s z ∈ Icc (-(1:ℝ)/2) (1/2))
    (hG : ∀ s z, g s z ∈ Icc (-(1:ℝ)/2) (1/2)) :
    Integrable (fun z ↦ gaussianMarginal a s z * (f s z-g s z)^2) := by
  have hf' := hf.comp (measurable_const.prodMk measurable_id : Measurable (fun z : ℝ ↦ (s,z)))
  have hg' := hg.comp (measurable_const.prodMk measurable_id : Measurable (fun z : ℝ ↦ (s,z)))
  exact integrable_weighted_unit_sq (gaussianMarginal_integrable a s hs)
    (fun z ↦ (gaussianMarginal_pos a s z).le) (hf'.sub hg')
    (fun z ↦ square_sub_le_one_of_half (hG s z) (hF s z))

theorem weightedSq_date (a : ℝ) {f g : Forecast}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hF : ∀ s z, f s z ∈ Icc (-(1:ℝ)/2) (1/2))
    (hG : ∀ s z, g s z ∈ Icc (-(1:ℝ)/2) (1/2)) :
    IntervalIntegrable (weightedSqDate a f g) volume (0:ℝ) 1 := by
  have hM : Measurable (weightedSqDate a f g) :=
    ((marginal_measurable a).mul ((hf.sub hg).pow_const 2)).stronglyMeasurable.integral_prod_right'.measurable
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ?_
  apply (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  have hi := weightedSq_row a s hs.1.le hf hg hF hG
  unfold weightedSqDate
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun z ↦
    mul_nonneg (gaussianMarginal_pos a s z).le (sq_nonneg _))), ←gaussianMarginal_integral a s hs.1.le]
  apply integral_mono hi (gaussianMarginal_integrable a s hs.1.le)
  intro z
  simpa using mul_le_mul_of_nonneg_left (square_sub_le_one_of_half (hG s z) (hF s z))
    (gaussianMarginal_pos a s z).le

private theorem weightedSq_ae_eq_of_zero (a : ℝ) {f g : Forecast}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hF : ∀ s z, f s z ∈ Icc (-(1:ℝ)/2) (1/2))
    (hG : ∀ s z, g s z ∈ Icc (-(1:ℝ)/2) (1/2))
    (h : (∫ s in (0:ℝ)..1, weightedSqDate a f g s) = 0) :
    ∀ᵐ z ∂(volume : Measure ℝ), ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) 1)), f s z = g s z := by
  have hnn (s z : ℝ) :
      0 ≤ gaussianMarginal a s z * (f s z-g s z)^2 :=
    mul_nonneg (gaussianMarginal_pos a s z).le (sq_nonneg _)
  have hdate := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
    (Eventually.of_forall fun s ↦ integral_nonneg (hnn s))
    (weightedSq_date a hf hg hF hG)).1 h
  have hrows : ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) 1)), ∀ᵐ z ∂(volume : Measure ℝ),
      f s z = g s z := by
    filter_upwards [hdate, ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs hmem
    have hZ := (integral_eq_zero_iff_of_nonneg (hnn s)
      (weightedSq_row a s hmem.1.le hf hg hF hG)).1 hs
    filter_upwards [hZ] with z hz
    rcases mul_eq_zero.mp hz with hbad | he
    · exact ((gaussianMarginal_pos a s z).ne' hbad).elim
    · exact sub_eq_zero.mp (pow_eq_zero he)
  exact (Measure.ae_ae_comm (p := fun s z ↦ f s z = g s z) (measurableSet_eq_fun hf hg)).1 hrows

theorem repeated_saddle_square_pos {b w : ℝ} (hb : 0 < b) (hw : w ∈ Ioo 0 1)
    {d : ℝ → ℝ} (hd : TerminalForecastAdmissible d) :
    0 < ∫ s in (0:ℝ)..1, weightedSqDate 0 (saddleForecast b w) (fun _ ↦ d) s := by
  have hsad := continuous_saddleForecast b w hw
  have hdm : Measurable (Function.uncurry (fun (_ : ℝ) ↦ d)) := hd.1.comp measurable_snd
  have hge : 0 ≤ ∫ s in (0:ℝ)..1, weightedSqDate 0 (saddleForecast b w) (fun _ ↦ d) s :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun s ↦ integral_nonneg
      (fun z ↦ mul_nonneg (gaussianMarginal_pos 0 s z).le (sq_nonneg _)))
  by_contra! hle
  have hev := weightedSq_ae_eq_of_zero 0 (f := saddleForecast b w) (g := fun _ ↦ d) hsad.measurable hdm
    (fun s z ↦ saddleForecast_bounded b w s z hw) (fun _ z ↦ hd.2 z)
    (le_antisymm hle hge)
  have hnz : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ 0 := by
    rw [ae_iff]
    simp
  have hbad : ∀ᵐ z ∂(volume : Measure ℝ), False := by
    filter_upwards [hev,hnz] with z hz hz0
    have hC : Continuous (fun s : ℝ ↦ saddleForecast b w s z) := by
      unfold saddleForecast
      refine Continuous.div (by fun_prop) (by fun_prop) (fun s ↦ ?_)
      have h : 0 ≤ (1-w)/w*Real.exp (b^2*s/2) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
      linarith [Real.cosh_pos (b*Real.sqrt s*z)]
    have hsub : Ioc (0:ℝ) 1 ⊆ closure (interior (Ioc (0:ℝ) 1)) := by
      rw [interior_Ioc,closure_Ioo zero_ne_one]
      exact Ioc_subset_Icc_self
    have he := Measure.eqOn_of_ae_eq hz hC.continuousOn continuous_const.continuousOn hsub
    have he' : EqOn (fun s : ℝ ↦ saddleForecast b w s z) (fun _ ↦ d z) (Icc (0:ℝ) 1) := by
      rw [← closure_Ioo zero_ne_one]
      exact (he.mono Ioo_subset_Ioc_self).closure hC continuous_const
    have h0 : saddleForecast b w 0 z = d z := he' (by norm_num)
    have h1 : saddleForecast b w 1 z = d z := he' (by norm_num)
    have hz' : d z = 0 := by simpa [saddleForecast] using h0.symm
    have den : 0 < 2*(Real.cosh (b*z)+(1-w)/w*Real.exp (b^2/2)) := by
      have hh : 0 ≤ (1-w)/w*Real.exp (b^2/2) := by
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr hw.2.le) hw.1.le) (Real.exp_nonneg _)
      linarith [Real.cosh_pos (b*z)]
    have hnum : Real.sinh (b*z) = 0 := by
      simpa [saddleForecast, hz', den.ne'] using h1
    exact (mul_ne_zero hb.ne' hz0) (by simpa using hnum)
  have hzero : (volume : Measure ℝ) univ = 0 := by simpa only [ae_iff,not_false_eq_true,setOf_true] using hbad
  have hc : (volume : Measure ℝ) (Icc (0:ℝ) 1) = 0 := measure_mono_null (subset_univ _) hzero
  norm_num [Real.volume_Icc] at hc


theorem oracle_measurable (a : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianOracle a p.1 p.2) := by
  unfold gaussianOracle
  rw [show (fun p : ℝ × ℝ ↦ Real.tanh (a * √p.1 * p.2) / 2) =
    (fun p : ℝ × ℝ ↦ Real.sinh (a * √p.1 * p.2) / Real.cosh (a * √p.1 * p.2) / 2) by
      simp [Real.tanh_eq_sinh_div_cosh]]
  exact (show Continuous _ by
    refine Continuous.div_const (Continuous.div (by fun_prop) (by fun_prop) ?_) _
    exact fun _ ↦ (Real.cosh_pos _).ne').measurable

theorem exact_saddle_mean (b w s z : ℝ) (hw : w ∈ Ioo 0 1) :
    weightedMean ((1-w)*gaussianMarginal 0 s z) (w*gaussianMarginal b s z)
      (gaussianOracle 0 s z) (gaussianOracle b s z) = saddleForecast b w s z := by
  rw [←gaussianBayes_twoPointPrior b w s z hw.1 hw.2]
  unfold gaussianBayes weightedMean
  rw [integral_twoPointPrior b w hw.1.le hw.2.le,
      integral_twoPointPrior b w hw.1.le hw.2.le]
  ring

/-- Decomposition of the actual weighted two-strength risks into their
Bayes minimum plus the two nonnegative weighted squared distances. -/
theorem contact_risk_decomposition (b w : ℝ) (hw : w ∈ Ioo 0 1)
    {f : Forecast} (hf : ForecastAdmissible f) :
    (1-w)*gaussianRisk 0 f + w*gaussianRisk b f =
      (1-w)*J 0 b w + w*J b b w +
        ((1-w)*(∫ s in (0:ℝ)..1, weightedSqDate 0 (saddleForecast b w) f s) +
          w*(∫ s in (0:ℝ)..1, weightedSqDate b (saddleForecast b w) f s)) := by
  let D := saddleForecast b w
  let O := fun a s z ↦ gaussianOracle a s z
  have hD : Measurable (Function.uncurry D) := (continuous_saddleForecast b w hw).measurable
  have hB : ∀ s z, D s z ∈ Icc (-(1:ℝ)/2) (1/2) :=
    fun s z ↦ saddleForecast_bounded b w s z hw
  have i1 a := weightedSq_date a (f := O a) (oracle_measurable a) hf.1 (gaussianOracle_bounded a) hf.2
  have i2 a := weightedSq_date a (f := O a) (oracle_measurable a) hD (gaussianOracle_bounded a) hB
  have i3 a := weightedSq_date a hD hf.1 hB hf.2
  change (1-w)*(∫ s in (0:ℝ)..1, weightedSqDate 0 (O 0) f s) +
      w*(∫ s in (0:ℝ)..1, weightedSqDate b (O b) f s) =
    (1-w)*(∫ s in (0:ℝ)..1, weightedSqDate 0 (O 0) D s) +
      w*(∫ s in (0:ℝ)..1, weightedSqDate b (O b) D s) +
    ((1-w)*(∫ s in (0:ℝ)..1, weightedSqDate 0 D f s) +
      w*(∫ s in (0:ℝ)..1, weightedSqDate b D f s))
  rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add ((i1 0).const_mul _) ((i1 b).const_mul _),
      ←intervalIntegral.integral_add ((i2 0).const_mul _) ((i2 b).const_mul _),
      ←intervalIntegral.integral_add ((i3 0).const_mul _) ((i3 b).const_mul _),
      ←intervalIntegral.integral_add (((i2 0).const_mul _).add ((i2 b).const_mul _))
          (((i3 0).const_mul _).add ((i3 b).const_mul _))]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs0 : 0 ≤ s := (show s ∈ Icc (0:ℝ) 1 by simpa [uIcc_of_le zero_le_one] using hs).1
  have r1 a := weightedSq_row a s hs0 (f := O a) (oracle_measurable a) hf.1 (gaussianOracle_bounded a) hf.2
  have r2 a := weightedSq_row a s hs0 (f := O a) (oracle_measurable a) hD (gaussianOracle_bounded a) hB
  have r3 a := weightedSq_row a s hs0 hD hf.1 hB hf.2
  simp only [weightedSqDate]
  rw [←integral_const_mul, ←integral_const_mul, ←integral_const_mul,
      ←integral_const_mul, ←integral_const_mul, ←integral_const_mul,
      ←integral_add ((r1 0).const_mul _) ((r1 b).const_mul _),
      ←integral_add ((r2 0).const_mul _) ((r2 b).const_mul _),
      ←integral_add ((r3 0).const_mul _) ((r3 b).const_mul _)]
  let P (z : ℝ) := (1-w)*(gaussianMarginal 0 s z*(O 0 s z-D s z)^2) +
      w*(gaussianMarginal b s z*(O b s z-D s z)^2)
  let Q (z : ℝ) := (1-w)*(gaussianMarginal 0 s z*(D s z-f s z)^2) +
      w*(gaussianMarginal b s z*(D s z-f s z)^2)
  change _ = (∫ z, P z) + (∫ z, Q z)
  have hP : Integrable P := ((r2 0).const_mul (1-w)).add ((r2 b).const_mul w)
  have hQ : Integrable Q := ((r3 0).const_mul (1-w)).add ((r3 b).const_mul w)
  rw [←integral_add hP hQ]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  let u := (1-w)*gaussianMarginal 0 s z
  let v := w*gaussianMarginal b s z
  have hpos : 0 < u+v := add_pos (mul_pos (sub_pos.mpr hw.2) (gaussianMarginal_pos ..))
    (mul_pos hw.1 (gaussianMarginal_pos ..))
  have h1 := weighted_square_decomposition u v (O 0 s z) (O b s z) (f s z) hpos.ne'
  have h2 := weighted_square_decomposition u v (O 0 s z) (O b s z) (D s z) hpos.ne'
  rw [exact_saddle_mean b w s z hw] at h1 h2
  change u*(O 0 s z-f s z)^2+v*(O b s z-f s z)^2 =
      _ at h1
  change u*(O 0 s z-D s z)^2+v*(O b s z-D s z)^2 =
      _ at h2
  dsimp [P,Q,Pi.add_def]
  dsimp [D] at *
  simp only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero] at h2
  dsimp [u,v] at h1 h2
  linear_combination h1 - h2

/-- Each bounded measurable time-independent forecast has worst-case regret
strictly above the value of a Gaussian saddle with contacts at zero and b. -/
theorem repeated_strict_of_contact_values {b w V : ℝ} (hb : 0 < b) (hw : w ∈ Ioo 0 1)
    (h0 : J 0 b w = V) (h1 : J b b w = V)
    {d : ℝ → ℝ} (hd : TerminalForecastAdmissible d) :
    V < sSup ((fun a ↦ gaussianRisk a (fun _ ↦ d)) '' Ici 0) := by
  let f : Forecast := fun _ ↦ d
  have hf : ForecastAdmissible f := ⟨hd.1.comp measurable_snd,fun _ z ↦ hd.2 z⟩
  have hupper : BddAbove ((fun a ↦ gaussianRisk a f) '' Ici 0) := by
    refine ⟨1,?_⟩
    rintro _ ⟨a,_,rfl⟩
    exact (gaussianRisk_bounded a f hf.2).2
  have h0' := le_csSup hupper (show gaussianRisk 0 f ∈ _ from
    mem_image_of_mem _ (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl))
  have h1' := le_csSup hupper (show gaussianRisk b f ∈ _ from
    mem_image_of_mem _ (show b ∈ Ici 0 from hb.le))
  have hpos := mul_pos (sub_pos.mpr hw.2) (repeated_saddle_square_pos hb hw hd)
  have hnn : 0 ≤ ∫ s in (0:ℝ)..1, weightedSqDate b (saddleForecast b w) f s :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one (fun s ↦ integral_nonneg
      (fun z ↦ mul_nonneg (gaussianMarginal_pos b s z).le (sq_nonneg _)))
  have hE := contact_risk_decomposition b w hw hf
  rw [h0,h1] at hE
  have hlt := add_pos_of_pos_of_nonneg hpos (mul_nonneg hw.1.le hnn)
  have hu := add_le_add (mul_le_mul_of_nonneg_left h0' (sub_nonneg.mpr hw.2.le))
                       (mul_le_mul_of_nonneg_left h1' hw.1.le)
  change V < sSup ((fun a ↦ gaussianRisk a f) '' Ici 0)
  linarith

#print axioms contact_risk_decomposition
#print axioms repeated_strict_of_contact_values

#print axioms repeated_saddle_square_pos
end
end MathProofs.SequentialRobustLearning
