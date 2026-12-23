import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathProofs.WassersteinRadialFluxNormalization

/-! A radial plateau scaled to a shrinking ball, with its exact inverse-radius derivative bound. -/
open Set Filter Metric MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff ENNReal InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
def shrinkingRadialProfile (r t : ℝ) : ℝ := Real.smoothTransition (2-4*(t/r^2))
def shrinkingRadialCutoff (r : ℝ) (x : E) : ℝ := shrinkingRadialProfile r (‖x‖^2)

theorem shrinkingRadialProfile_smooth (r : ℝ) : ContDiff ℝ ∞ (shrinkingRadialProfile r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const _)))

theorem shrinkingRadialProfile_off {r t : ℝ} (hr : 0 < r) (ht : r^2 ≤ t) :
    shrinkingRadialProfile r t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 1 ≤ t/r^2 := (le_div_iff₀ (by positivity : 0 < r^2)).mpr (by simpa using ht)
  linarith

theorem shrinkingRadialCutoff_smooth (r : ℝ) : ContDiff ℝ ∞ (shrinkingRadialCutoff (d:=d) r) :=
  (shrinkingRadialProfile_smooth r).comp (contDiff_norm_sq ℝ)

theorem shrinkingRadialCutoff_eq_scale {r : ℝ} (hr : 0 < r) (x : E) :
    shrinkingRadialCutoff r x = shrinkingRadialCutoff 1 (r⁻¹ • x) := by
  unfold shrinkingRadialCutoff shrinkingRadialProfile
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),one_pow,div_one]
  congr 3
  rw [mul_pow, inv_pow, div_eq_mul_inv,mul_comm]
  
theorem shrinkingRadialCutoff_support {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (shrinkingRadialCutoff (d:=d) r) ∧
      tsupport (shrinkingRadialCutoff (d:=d) r) ⊆ ball (0:E) r := by
  have hsub : tsupport (shrinkingRadialCutoff (d:=d) r) ⊆ {x : E | ‖x‖^2 ≤ (3/4)*r^2} := by
    apply closure_minimal _ (isClosed_le (continuous_norm.pow 2) continuous_const)
    intro x hx
    by_contra! h
    apply hx
    apply Real.smoothTransition.zero_of_nonpos
    have h' : (3:ℝ)/4*r^2 < ‖x‖^2 := lt_of_not_ge h
    have hd := (lt_div_iff₀ (by positivity : 0 < r^2)).mpr h'
    linarith
  have sub : tsupport (shrinkingRadialCutoff (d:=d) r) ⊆ ball (0:E) r := by
    intro x hx
    have hh := hsub hx
    change ‖x‖^2 ≤ (3/4)*r^2 at hh
    rw [mem_ball, dist_zero_right]
    by_contra! e
    nlinarith [mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ ‖x‖+r by positivity)]
  exact ⟨(isCompact_closedBall (0:E) r).of_isClosed_subset (isClosed_tsupport _)
    (sub.trans ball_subset_closedBall),sub⟩

theorem shrinkingRadialProfile_zero_value {r : ℝ} :
    shrinkingRadialProfile r 0 = 1 := by
  unfold shrinkingRadialProfile
  apply Real.smoothTransition.one_of_one_le
  norm_num

theorem shrinkingRadialCutoff_eventually_one {r : ℝ} (hr : 0 < r) :
    shrinkingRadialCutoff (d:=d) r =ᶠ[𝓝 (0:E)] fun _ ↦ 1 := by
  filter_upwards [ball_mem_nhds (0:E) (show 0 < r/2 by positivity)] with x hx
  have q : ‖x‖ < r/2 := by simpa only [mem_ball,dist_zero_right] using hx
  apply Real.smoothTransition.one_of_one_le
  have h : ‖x‖^2/r^2 ≤ 1/4 := (div_le_iff₀ (by positivity : 0 < r^2)).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr q.le) (show 0 ≤ r/2+‖x‖ by positivity)])
  linarith

theorem shrinkingRadialCutoff_abs_le_one {r : ℝ} (x : E) :
    |shrinkingRadialCutoff r x| ≤ 1 := by
  unfold shrinkingRadialCutoff shrinkingRadialProfile
  exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2-4*(‖x‖^2/r^2))],
    Real.smoothTransition.le_one _⟩

theorem shrinkingRadialCutoff_fderiv_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (r : ℝ), 0 < r → ∀ x : E,
      ‖fderiv ℝ (shrinkingRadialCutoff r) x‖ ≤ A/r := by
  let b : E → ℝ := shrinkingRadialCutoff 1
  have bs := shrinkingRadialCutoff_smooth (d:=d) 1
  have bc := (shrinkingRadialCutoff_support (d:=d) (by norm_num : 0 < (1:ℝ))).1
  obtain ⟨A,bA⟩ := (bc.fderiv (𝕜:=ℝ)).exists_bound_of_continuous (bs.continuous_fderiv (by simp))
  refine ⟨A,(norm_nonneg _).trans (bA 0),?_⟩
  intro r hr x
  let L : E →L[ℝ] E := r⁻¹ • ContinuousLinearMap.id ℝ E
  have eq : shrinkingRadialCutoff (d:=d) r = b ∘ L := funext (shrinkingRadialCutoff_eq_scale hr)
  rw [eq, ((bs.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  have h : (fderiv ℝ b (L x)).comp L = r⁻¹ • fderiv ℝ b (L x) := by
    ext y
    change fderiv ℝ b (L x) (r⁻¹ • y) = r⁻¹ • fderiv ℝ b (L x) y
    simp
  rw [h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  simpa only [div_eq_inv_mul] using mul_le_mul_of_nonneg_left (bA (L x)) (inv_nonneg.mpr hr.le)

#print axioms shrinkingRadialCutoff_support
#print axioms shrinkingRadialCutoff_eventually_one
#print axioms shrinkingRadialCutoff_fderiv_bound
end
end WassersteinHarmonicMapUniqueness
