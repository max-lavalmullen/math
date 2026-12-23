import MathProofs.WassersteinEulerLocalTransport
import MathProofs.WassersteinSmoothFluxTimeIntegrable

/-! The abstract weak one-step estimate applies to the smooth densities
on every time-translated interior Euler interval. -/
open MeasureTheory Set Filter Function
open scoped ENNReal ContDiff Topology Interval
namespace WassersteinHarmonicMapUniqueness
noncomputable section
set_option maxHeartbeats 1400000
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

theorem smooth_density_euler_step {r : P → ℝ} (rc : Continuous r)
    (r0 : ∀ x, 0 ≤ r x) {V : P → Y} (Vs : ContDiff ℝ 1 V)
    {a h M A B L werr : ℝ} (hh : 0 ≤ h)
    (mV : ∀ t ∈ Icc a (a+h), ∀ z, ‖V (t,z)‖ ≤ M)
    (dV : ∀ z, ‖fderiv ℝ (fun z : Y ↦ V (a,z)) z‖ ≤ L)
    (tV : ∀ t ∈ Icc a (a+h), ∀ z, ‖V (t,z)-V (a,z)‖ ≤ werr)
    {f : Y → ℝ} (fs : ContDiff ℝ 2 f) (fc : HasCompactSupport f)
    (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hA : ∀ z, ‖fderiv ℝ f z‖ ≤ A) (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B) :
    let μ (t : ℝ) : Measure Y := volume.withDensity (fun z ↦ ENNReal.ofReal (r (t,z)))
    (∀ t ∈ Icc a (a+h), IsProbabilityMeasure (μ t)) →
    (∀ g : Y → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ t ∈ Icc a (a+h),
      HasDerivAt (fun u ↦ ∫ z, g z*r (u,z) ∂volume)
        (∫ z, r (t,z)*fderiv ℝ g z (V (t,z)) ∂volume) t) →
    |(∫ z, f z ∂μ (a+h))-(∫ z, f (z+h • V (a,z)) ∂μ a)| ≤
      A*werr*h+(B*M^2+A*L*M/2)*h^2 := by
  intro μ pm hw
  let r' (p : P) := r (a+p.1,p.2)
  let V' (p : P) := V (a+p.1,p.2)
  let μ' (u : ℝ) := μ (a+u)
  have rc' : Continuous r' := rc.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have Vc' : Continuous V' := Vs.continuous.comp
    ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have sh (u : ℝ) (hu : u ∈ Icc 0 h) : a+u ∈ Icc a (a+h) := by
    exact ⟨le_add_of_nonneg_right hu.1,add_le_add_left hu.2 a⟩
  have p' (u : ℝ) (hu : u ∈ Icc 0 h) : IsProbabilityMeasure (μ' u) := pm _ (sh u hu)
  have cV (t : ℝ) : ContDiff ℝ 1 (fun z : Y ↦ V' (t,z)) := by
    change ContDiff ℝ 1 (fun z : Y ↦ V (a+t,z))
    exact Vs.comp (contDiff_const.prodMk contDiff_id)
  have mV' (t : ℝ) (ht : t ∈ Icc 0 h) (z : Y) : ‖V' (t,z)‖ ≤ M := mV _ (sh t ht) z
  have e (z : Y) : V' (0,z) = V (a,z) := by simp [V']
  have dV' (z : Y) : ‖fderiv ℝ (fun z : Y ↦ V' (0,z)) z‖ ≤ L := by simp_rw [e]; exact dV z
  have tV' (t : ℝ) (ht : t ∈ Icc 0 h) (z : Y) : ‖V' (t,z)-V' (0,z)‖ ≤ werr := by
    rw [e]
    exact tV _ (sh t ht) z
  have weak (g : Y → ℝ) (gs : ContDiff ℝ 1 g) (gc : HasCompactSupport g)
      (t : ℝ) (ht : t ∈ Icc 0 h) :
      HasDerivAt (fun u ↦ ∫ z, g z ∂μ' u) (∫ z, fderiv ℝ g z (V' (t,z)) ∂μ' t) t := by
    have H0 := density_weak_identity_as_measure rc.measurable r0 (hw g gs gc _ (sh t ht))
    change HasDerivAt (fun u ↦ ∫ z, g z ∂μ u)
      (∫ z, fderiv ℝ g z (V' (t,z)) ∂μ' t) (a+t) at H0
    have tr : HasDerivAt (fun u : ℝ ↦ a+u) 1 t := (hasDerivAt_id t).const_add a
    simpa only [mul_one] using H0.comp t tr
  have iFlux := smooth_density_test_flux_interval_integrable rc' (fun p ↦ r0 (a+p.1,p.2))
    Vc' (fs.of_le (by norm_num)) fc 0 h
  have H0 := euler_local_consistency_from_weak_laws μ' hh p' cV mV' dV' tV' weak fs fc
    A0 B0 hA hB iFlux
  simpa only [e,μ',add_zero] using H0

#print axioms smooth_density_euler_step
end
end WassersteinHarmonicMapUniqueness
