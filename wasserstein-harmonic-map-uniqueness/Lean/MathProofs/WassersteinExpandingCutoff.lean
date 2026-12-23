import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Norm

/-! Expanding smooth target cutoffs, equal to one locally at each fixed
point for all sufficiently large radii, with the exact inverse-radius
bound on the derivative. -/
open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def targetUnitBump : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩

def expandingTargetCutoff (r : ℝ) (y : E) : ℝ :=
  targetUnitBump E (r⁻¹ • y)

theorem expandingTargetCutoff_smooth (r : ℝ) :
    ContDiff ℝ ∞ (expandingTargetCutoff E r) :=
  (targetUnitBump E).contDiff.comp ((r⁻¹ • ContinuousLinearMap.id ℝ E).contDiff)

theorem expandingTargetCutoff_compact {r : ℝ} (hr : r ≠ 0) :
    HasCompactSupport (expandingTargetCutoff E r) :=
  (targetUnitBump E).hasCompactSupport.comp_smul (inv_ne_zero hr)

theorem expandingTargetCutoff_atLeastZero (r : ℝ) (y : E) :
    0 ≤ expandingTargetCutoff E r y :=
  (targetUnitBump E).nonneg (x := r⁻¹ • y)

theorem expandingTargetCutoff_atMostOne (r : ℝ) (y : E) :
    expandingTargetCutoff E r y ≤ 1 :=
  (targetUnitBump E).le_one (x := r⁻¹ • y)

theorem expandingTargetCutoff_one {r : ℝ} (hr : 0 < r) {y : E} (hy : ‖y‖ ≤ r) :
    expandingTargetCutoff E r y = 1 := by
  apply (targetUnitBump E).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  change r⁻¹*‖y‖ ≤ 1
  calc
    _ ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr.le)
    _ = _ := inv_mul_cancel₀ hr.ne'

theorem expandingTargetCutoff_eventually_one {r : ℝ} {y : E} (hy : ‖y‖ < r) :
    expandingTargetCutoff E r =ᶠ[𝓝 y] fun _ ↦ 1 := by
  have H : {z : E | ‖z‖ < r} ∈ 𝓝 y := isOpen_lt continuous_norm continuous_const |>.mem_nhds hy
  filter_upwards [H] with z hz
  exact expandingTargetCutoff_one E ((norm_nonneg y).trans_lt hy) hz.le

theorem expandingTargetCutoff_gradient_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → ∀ y : E,
      ‖fderiv ℝ (expandingTargetCutoff E r) y‖ ≤ C/r := by
  let φ : E → ℝ := targetUnitBump E
  have hφ : ContDiff ℝ ∞ φ := (targetUnitBump E).contDiff
  have cD := hφ.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := ((targetUnitBump E).hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous cD
  refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
  intro r hr y
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have H := ((hφ.differentiable (by simp) (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  change ‖fderiv ℝ (φ ∘ L) y‖ ≤ _
  rw [H]
  have e : (fderiv ℝ φ (L y)).comp L = r⁻¹ • fderiv ℝ φ (L y) := by
    apply ContinuousLinearMap.ext
    intro z
    change fderiv ℝ φ (L y) (r⁻¹ • z) = r⁻¹ • fderiv ℝ φ (L y) z
    simp
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  calc
    _ ≤ r⁻¹*C := mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr hr.le)
    _ = _ := by ring

#print axioms expandingTargetCutoff_gradient_bound
end
end WassersteinHarmonicMapUniqueness
