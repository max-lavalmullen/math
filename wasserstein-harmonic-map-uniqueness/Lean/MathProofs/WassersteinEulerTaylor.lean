import MathProofs.WassersteinEulerWeakDefect
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Straight frozen-velocity Euler steps have the exact quadratic Taylor
remainder used in the weak endpoint comparison. -/
open MeasureTheory Set
open scoped Interval ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem frozen_euler_taylor_remainder {f : E → ℝ} (fs : ContDiff ℝ 1 f)
    {B : ℝ} (lip : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖ ≤ B*‖y-x‖)
    {h : ℝ} (hh : 0 ≤ h) (x v : E) :
    |f (x+h • v)-f x-h*fderiv ℝ f x v| ≤ (B*‖v‖^2/2)*h^2 := by
  let p := fderiv ℝ f x v
  let q (s : ℝ) := fderiv ℝ f (x+s • v) v
  let g (s : ℝ) := f (x+s • v)
  have dq (s : ℝ) : HasDerivAt g (q s) s := by
    have line : HasDerivAt (fun u : ℝ ↦ x+u • v) v s :=
      (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const v) |>.congr_deriv (by simp)
    exact (fs.differentiable_one (x:=x+s • v)).hasFDerivAt.comp_hasDerivAt s line
  have cq : Continuous q :=
    ((fs.continuous_fderiv le_rfl).comp (by fun_prop : Continuous fun s : ℝ ↦ x+s • v)).clm_apply
      continuous_const
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ dq s)
    (cq.intervalIntegrable 0 h)
  have bd (s : ℝ) (hs : s ∈ Icc 0 h) : |q s-p| ≤ 0+(B*‖v‖^2)*s := by
    have op : |q s-p| ≤ ‖fderiv ℝ f (x+s • v)-fderiv ℝ f x‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact (fderiv ℝ f (x+s • v)-fderiv ℝ f x).le_opNorm v
    have L := (mul_le_mul_of_nonneg_right (lip x (x+s • v)) (norm_nonneg v))
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1] at L
    exact op.trans (L.trans_eq (by ring))
  have T := euler_local_weak_defect hh (cq.intervalIntegrable 0 h) bd
    (e:=h*p) (C:=0) (by simp)
  rw [I] at T
  simpa only [g,p,zero_smul,add_zero,zero_mul,zero_add] using T

#print axioms frozen_euler_taylor_remainder
end
end WassersteinHarmonicMapUniqueness
