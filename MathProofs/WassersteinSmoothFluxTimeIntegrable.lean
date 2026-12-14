import MathProofs.WassersteinBalancedLineMeasure
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Compact tests make the time-dependent flux interval integrable even
without a uniform density bound for all times and positions. -/
open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped ENNReal ContDiff Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1200000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem smooth_density_test_flux_interval_integrable {r : P → ℝ} (rc : Continuous r)
    (r0 : ∀ x, 0 ≤ r x) {V : P → Y} (Vc : Continuous V)
    {f : Y → ℝ} (fs : ContDiff ℝ 1 f) (fc : HasCompactSupport f) (a b : ℝ) :
    let μ (t : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (t,z)))
    IntervalIntegrable (fun t ↦ ∫ z, fderiv ℝ f z (V (t,z)) ∂μ t) volume a b := by
  intro μ
  let K := tsupport (fderiv ℝ f)
  let ν := (volume : Measure Y).restrict K
  let G (p : P) := r p*fderiv ℝ f p.2 (V p)
  have cG : Continuous G := rc.mul (((fs.continuous_fderiv le_rfl).comp continuous_snd).clm_apply Vc)
  have cK : IsCompact K := fc.fderiv ℝ
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr cK.measure_lt_top.ne
  obtain ⟨C,BC⟩ := (isCompact_uIcc.prod cK).exists_bound_of_continuousOn
    (f:=G) (s:=uIcc a b ×ˢ K) cG.continuousOn
  have cr : ContinuousOn (fun t ↦ ∫ z, G (t,z) ∂ν) (uIcc a b) := by
    apply continuousOn_of_dominated (bound := fun _ ↦ C)
    · exact fun t _ ↦ (cG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro t ht
      filter_upwards [ae_restrict_mem cK.measurableSet] with z hz
      exact BC (t,z) ⟨ht,hz⟩
    · exact integrable_const _
    · exact ae_of_all _ fun z ↦ (cG.comp (continuous_id.prodMk continuous_const)).continuousOn
  have eq (t : ℝ) : (∫ z, fderiv ℝ f z (V (t,z)) ∂μ t) = ∫ z, G (t,z) ∂ν := by
    have m : Measurable (fun z ↦ ENNReal.ofReal (r (t,z))) :=
      (rc.measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [show μ t = _ from rfl,integral_withDensity_eq_integral_toReal_smul m
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (r0 _),smul_eq_mul]
    change (∫ z, G (t,z) ∂volume) = ∫ z, G (t,z) ∂ν
    rw [show ν = volume.restrict K from rfl,← integral_indicator cK.measurableSet]
    apply integral_congr_ae
    refine ae_of_all _ fun z ↦ ?_
    change G (t,z) = K.indicator (fun z ↦ G (t,z)) z
    by_cases hz : z ∈ K
    · exact (indicator_of_mem hz (fun z : Y ↦ G (t,z))).symm
    · rw [indicator_of_notMem hz]
      unfold G
      rw [show fderiv ℝ f z = 0 from by
        by_contra hf
        exact hz (subset_closure hf)]
      simp
  simp_rw [eq]
  exact cr.intervalIntegrable

#print axioms smooth_density_test_flux_interval_integrable
end
end WassersteinHarmonicMapUniqueness
