import MathProofs.WassersteinRadialKernelSupport
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Normalize the actual positive radial kernel and use the Lebesgue
differentiation theorem for its true shrinking supports. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def radialKernelMass (d : ℕ) : ℝ := ∫ x : SourceEuclidean d, harmonicRadialKernel x

theorem radialKernelMass_pos (d : ℕ) : 0 < radialKernelMass d :=
  harmonicRadialKernel_positive_mass

def normalizedRadialDensity (c : E) (r : ℝ) (x : E) : ℝ :=
  (radialKernelMass d)⁻¹ * radialKernelScale r (x-c)

theorem radialKernelScale_mass {r : ℝ} (hr : 0 < r) (c : E) :
    (∫ x, radialKernelScale r (x-c)) = radialKernelMass d := by
  unfold radialKernelScale
  simp_rw [integral_const_mul,sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun x : E ↦ harmonicRadialKernel (r⁻¹ • x))]
  rw [Measure.integral_comp_inv_smul ℒ harmonicRadialKernel r]
  rw [finrank_euclideanSpace_fin,abs_of_nonneg (pow_nonneg hr.le _),zpow_neg,zpow_natCast,smul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]
  rfl

theorem normalizedRadialDensity_mass {r : ℝ} (hr : 0 < r) (c : E) :
    (∫ x, normalizedRadialDensity c r x) = 1 := by
  simp only [normalizedRadialDensity,integral_const_mul,radialKernelScale_mass hr,
    inv_mul_cancel₀ (radialKernelMass_pos d).ne']

theorem harmonicRadialKernel_le_one (x : E) : harmonicRadialKernel x ≤ 1 := by
  let s := 1-‖x‖^2
  change expNegInvGlue s ≤ 1
  by_cases h : s ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h]; norm_num
  · simp only [expNegInvGlue,if_neg h,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (inv_nonneg.mpr (le_of_lt (lt_of_not_ge h)))

theorem normalizedRadialDensity_bound {r : ℝ} (hr : 0 < r) (c x : E) :
    |normalizedRadialDensity c r x| ≤
      ((radialKernelMass d)⁻¹ * (ℒ).real (Metric.closedBall (0:E) 1)) / (ℒ).real (Metric.closedBall c r) := by
  have m := radialKernelMass_pos d
  have v : 0 < (ℒ).real (Metric.closedBall (0:E) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos ℒ _ zero_lt_one).ne'
      (isCompact_closedBall (0:E) 1).measure_lt_top.ne
  unfold normalizedRadialDensity radialKernelScale
  rw [zpow_neg,zpow_natCast,abs_of_nonneg (by
    exact mul_nonneg (inv_nonneg.mpr m.le)
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (harmonicRadialKernel_nonneg _)))]
  rw [Measure.addHaar_real_closedBall' ℒ c hr.le,finrank_euclideanSpace_fin]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg hr.le _))
    (harmonicRadialKernel_le_one _)) (inv_nonneg.mpr m.le)).trans_eq ?_
  field_simp [hr.ne',v.ne'] <;> ring

theorem normalizedRadialDensity_support {r : ℝ} (hr : 0 < r) (c : E) :
    Function.support (normalizedRadialDensity c r) ⊆ Metric.closedBall c r := by
  intro x hx
  by_contra h
  have P : r ≤ ‖x-c‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm] at h
    exact (lt_of_not_ge h).le
  exact hx (by simp [normalizedRadialDensity,radialKernelScale_zero hr P])

theorem radial_average_ae_tendsto {u : E → ℝ} (hu : LocallyIntegrable u ℒ) :
    ∀ᵐ c ∂ℒ, Tendsto (fun r : ℝ ↦ ∫ y, normalizedRadialDensity c r y * u y)
      (𝓝[>] 0) (𝓝 (u c)) := by
  filter_upwards [(Besicovitch.vitaliFamily ℒ).ae_tendsto_average_norm_sub hu] with c hc
  have hball := hc.comp (Besicovitch.tendsto_filterAt ℒ c)
  simp only at hball
  have P : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  exact tendsto_integral_smul_of_tendsto_average_norm_sub
    ((radialKernelMass d)⁻¹ * (ℒ).real (Metric.closedBall (0:E) 1)) hball
    (Eventually.of_forall (fun _ ↦ hu.integrableOn_isCompact (isCompact_closedBall _ _)))
    (tendsto_const_nhds.congr' (P.mono (fun r hr ↦ (normalizedRadialDensity_mass hr c).symm)))
    (P.mono (fun _ hr ↦ normalizedRadialDensity_support hr c))
    (P.mono (fun _ hr x ↦ normalizedRadialDensity_bound hr c x))

#print axioms normalizedRadialDensity_mass
#print axioms normalizedRadialDensity_bound
#print axioms radial_average_ae_tendsto
end
end WassersteinHarmonicMapUniqueness
