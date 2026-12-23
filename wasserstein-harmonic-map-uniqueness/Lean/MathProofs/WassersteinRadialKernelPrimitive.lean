import MathProofs.WassersteinEuclideanDirichletGraph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A concrete nonnegative radial compact kernel `k` and its radial
primitive `p` with exact identity ∇p(x) = k(x) x. This is the compact
test needed to show that local harmonic averages do not depend on scale. -/
open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

def harmonicProfile (s : ℝ) : ℝ := expNegInvGlue (1-s)

def harmonicPrimitive (s : ℝ) : ℝ := (1/2)*(∫ t in (1:ℝ)..s, harmonicProfile t)

def harmonicRadialKernel (x : E) : ℝ := harmonicProfile (‖x‖^2)

def harmonicRadialPrimitive (x : E) : ℝ := harmonicPrimitive (‖x‖^2)

theorem harmonicProfile_smooth : ContDiff ℝ ∞ harmonicProfile :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem harmonicPrimitive_hasDerivAt (s : ℝ) :
    HasDerivAt harmonicPrimitive ((1/2)*harmonicProfile s) s := by
  have c := harmonicProfile_smooth.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter
    c.continuousAt).const_mul _

theorem harmonicPrimitive_smooth : ContDiff ℝ ∞ harmonicPrimitive := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      (fun x ↦ (harmonicPrimitive_hasDerivAt x).continuousAt))
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (harmonicPrimitive_hasDerivAt s).differentiableAt,by simp,?_⟩
    have e : deriv harmonicPrimitive = fun s ↦ (1/2)*harmonicProfile s :=
      funext fun s ↦ (harmonicPrimitive_hasDerivAt s).deriv
    rw [e]
    exact (contDiff_infty.mp harmonicProfile_smooth n).const_smul (1/2 : ℝ)

theorem harmonicRadialKernel_smooth : ContDiff ℝ ∞ (harmonicRadialKernel (d:=d)) :=
  harmonicProfile_smooth.comp (contDiff_norm_sq ℝ)

theorem harmonicRadialPrimitive_smooth : ContDiff ℝ ∞ (harmonicRadialPrimitive (d:=d)) :=
  harmonicPrimitive_smooth.comp (contDiff_norm_sq ℝ)

theorem harmonicRadialKernel_compact : HasCompactSupport (harmonicRadialKernel (d:=d)) := by
  apply (isCompact_closedBall (0:E) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  have hz : 1 ≤ ‖x‖ := by
    have H : ¬ ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using h
    linarith
  have z : harmonicRadialKernel x = 0 :=
    expNegInvGlue.zero_of_nonpos (by nlinarith [sq_nonneg (‖x‖-1)])
  exact hx z

theorem harmonicRadialPrimitive_compact : HasCompactSupport (harmonicRadialPrimitive (d:=d)) := by
  apply (isCompact_closedBall (0:E) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  have hz : 1 ≤ ‖x‖ := by
    have H : ¬ ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using h
    linarith
  have hS : 1 ≤ ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]
  have ff : EqOn harmonicProfile 0 (uIcc (1:ℝ) (‖x‖^2)) := by
    intro s hs
    rw [uIcc_of_le hS] at hs
    exact expNegInvGlue.zero_of_nonpos (by linarith [hs.1])
  apply hx
  unfold harmonicRadialPrimitive harmonicPrimitive
  rw [intervalIntegral.integral_congr ff]
  simp

theorem harmonicRadialPrimitive_gradient (x : E) :
    gradient harmonicRadialPrimitive x = harmonicRadialKernel x • x := by
  apply ext_inner_right ℝ
  intro z
  rw [gradient_inner_eq_fderiv,real_inner_smul_left]
  have A := (harmonicPrimitive_hasDerivAt (‖x‖^2)).hasFDerivAt
  have B := A.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change fderiv ℝ (harmonicPrimitive ∘ fun y : E ↦ ‖y‖^2) x z =
    harmonicRadialKernel x * inner ℝ x z
  rw [B.fderiv]
  simp [harmonicRadialKernel]
  ring

theorem harmonicRadialKernel_nonneg (x : E) : 0 ≤ harmonicRadialKernel x :=
  expNegInvGlue.nonneg _

theorem harmonicRadialKernel_positive_mass :
    0 < ∫ x : E, harmonicRadialKernel x := by
  have hC := (harmonicRadialKernel_smooth (d:=d)).continuous
  have hI : Integrable (harmonicRadialKernel (d:=d)) (volume : Measure E) :=
    hC.integrable_of_hasCompactSupport harmonicRadialKernel_compact
  apply (integral_pos_iff_support_of_nonneg harmonicRadialKernel_nonneg hI).2
  apply hC.isOpen_support.measure_pos volume
  refine ⟨0,?_⟩
  apply ne_of_gt
  exact expNegInvGlue.pos_of_pos (by simp)

#print axioms harmonicRadialKernel_positive_mass
#print axioms harmonicPrimitive_smooth
#print axioms harmonicRadialKernel_compact
#print axioms harmonicRadialPrimitive_compact
#print axioms harmonicRadialPrimitive_gradient
end
end WassersteinHarmonicMapUniqueness
