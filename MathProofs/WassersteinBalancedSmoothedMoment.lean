import MathProofs.WassersteinPhaseSmoothedMoment
import MathProofs.WassersteinSpatialMomentError

/-! The balanced law's expectation is a genuine time average of actual
kernel expectations after spatial smoothing, plus its stationary floor. -/
open MeasureTheory MeasureTheory.Measure Set Filter ProbabilityTheory Function
open scoped ENNReal Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1600000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ × Y)

theorem phase_balanced_test_moment {s t ε : ℝ} (l : Kernel ℝ Y) [IsMarkovKernel l]
    {η : ℝ → ℝ} (ηc : Continuous η) (ηk : HasCompactSupport η)
    (η0 : ∀ u, 0 ≤ η u) (ηn : (∫ u, η u ∂volume) = 1)
    (ηS : ∀ u ∉ Icc (-ε) ε, η u = 0) (ht : ε < t) (hs : t+ε ≤ s)
    {χ c f : Y → ℝ} (χc : Continuous χ) (χk : HasCompactSupport χ)
    (χ0 : ∀ z, 0 ≤ χ z) (χn : (∫ z, χ z ∂volume) = 1)
    (cc : Continuous c) (ci : Integrable c volume) (c0 : ∀ z, 0 ≤ c z)
    (fc : Continuous f) (fk : HasCompactSupport f)
    {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) :
    let J := phaseLineTime s
    let ρ := J.compProd l
    let r := phaseBalancedDensity ρ η χ c δ
    (∫ z, f z ∂(volume.withDensity fun z ↦ ENNReal.ofReal (r (t,z)))) =
      (1-δ)*(∫ u, η (t-u)*(∫ y, spatialSmoothedTest volume χ f y ∂l u) ∂J)
        +δ*(∫ z, c z*f z ∂volume) := by
  intro J ρ r
  haveI : IsFiniteMeasure J := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  haveI : IsFiniteMeasure ρ := inferInstanceAs (IsFiniteMeasure (J.compProd l))
  obtain ⟨B,hB⟩ := compact_fun_uniform_norm_bound fc fk
  obtain ⟨C,hC⟩ := compact_fun_uniform_norm_bound ηc ηk
  obtain ⟨D,hD⟩ := compact_fun_uniform_norm_bound χc χk
  have iχ := χc.integrable_of_hasCompactSupport χk (μ:=volume)
  let F (z : Y) := phaseProductDensity ρ η χ (t,z)
  have eq (z : Y) : F z = ∫ p : P, χ (z-p.2)*η (t-p.1) ∂ρ := by
    unfold F phaseProductDensity
    simp only [mul_comm]
  have I := phase_regularized_density_mass l ηc.measurable η0
    (ηc.integrable_of_hasCompactSupport ηk) ηn ⟨C,fun u ↦ (le_abs_self _).trans (hC u)⟩
    ηS ht hs χc.measurable χ0 iχ χn ⟨D,fun z ↦ (le_abs_self _).trans (hD z)⟩
  have iF : Integrable F volume := by
    rw [funext eq]
    exact I.1
  have i1 : Integrable (fun z ↦ (1-δ)*(f z*F z)) volume :=
    (iF.bdd_mul fc.aestronglyMeasurable ⟨B,hB⟩).const_mul _
  have i2 : Integrable (fun z ↦ δ*(c z*f z)) volume := by
    simpa only [mul_comm (c _) (f _)] using
      (ci.bdd_mul fc.aestronglyMeasurable ⟨B,hB⟩).const_mul δ
  have mF : Measurable F := by
    have m : Measurable (fun z : Y×P ↦ η (t-z.2.1)*χ (z.1-z.2.2)) :=
      (ηc.measurable.comp (measurable_const.sub (measurable_fst.comp measurable_snd))).mul
        (χc.measurable.comp (measurable_fst.sub (measurable_snd.comp measurable_snd)))
    exact m.stronglyMeasurable.integral_prod_right'.measurable
  have mr : Measurable (fun z ↦ r (t,z)) :=
    (measurable_const.mul mF).add (measurable_const.mul cc.measurable)
  have p (z : Y) : 0 ≤ r (t,z) := phase_balanced_density_nonneg ρ η0 χ0 c0 δ0 δ1 _
  rw [integral_withDensity_eq_integral_toReal_smul mr.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (p _),smul_eq_mul]
  have e : (fun z ↦ r (t,z)*f z) =
      fun z ↦ (1-δ)*(f z*F z)+δ*(c z*f z) := by
    funext z
    change ((1-δ)*F z+δ*c z)*f z = _
    ring
  rw [e,integral_add i1 i2,integral_const_mul,integral_const_mul]
  rw [show (∫ z, f z*F z ∂volume) = _ from phase_product_test_moment ρ ηc ηk χc χk χ0 χn fc fk t]
  congr 1
  congr 1
  let G := spatialSmoothedTest (volume : Measure Y) χ f
  have mg := spatial_smoothed_test_measurable (volume : Measure Y) χc.measurable fc.measurable
  have gB := spatial_smoothed_test_bound (volume : Measure Y) iχ χ0 χn hB
  have iG : Integrable (fun p : P ↦ η (t-p.1)*G p.2) ρ := by
    apply Integrable.of_bound (((ηc.measurable.comp (measurable_const.sub measurable_fst)).mul
      (mg.comp measurable_snd)).aestronglyMeasurable) (C*B)
    exact ae_of_all _ fun p ↦ by
      change ‖η (t-p.1)*G p.2‖ ≤ C*B
      rw [norm_mul]
      exact mul_le_mul (hC _) (gB _) (norm_nonneg _) ((norm_nonneg (η 0)).trans (hC 0))
  change (∫ p : P, η (t-p.1)*G p.2 ∂ρ) =
    ∫ u, η (t-u)*(∫ y, G y ∂l u) ∂J
  rw [show ρ = J.compProd l from rfl, Measure.integral_compProd iG]
  apply integral_congr_ae
  exact ae_of_all _ fun u ↦ integral_const_mul (η (t-u)) G

#print axioms phase_balanced_test_moment
end
end WassersteinHarmonicMapUniqueness
