import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! A smooth nonnegative cutoff has quadratic vanishing of its
first derivative, with explicit constants from the Hessian bound. -/
open Set Filter ContinuousLinearMap
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness

theorem quadratic_tangent_upper_of_deriv2 {f : ℝ → ℝ} {M : ℝ}
    (hf : Differentiable ℝ f) (hd : Differentiable ℝ (deriv f))
    (hM : ∀ x, deriv (deriv f) x ≤ M) (x y : ℝ) :
    f y ≤ f x + deriv f x*(y-x) + M/2*(y-x)^2 := by
  let g (z : ℝ) := M/2*z^2-f z
  have h1 (z : ℝ) : HasDerivAt g (M*z-deriv f z) z := by
    have F := ((((hasDerivAt_id z).pow 2).const_mul (M/2))).sub (hf z).hasDerivAt
    convert F using 1 <;> simp <;> ring
  have gd : Differentiable ℝ g := fun z ↦ (h1 z).differentiableAt
  have eq : deriv g = fun z ↦ M*z-deriv f z := funext fun z ↦ (h1 z).deriv
  have h2 (z : ℝ) : HasDerivAt (deriv g) (M-deriv (deriv f) z) z := by
    rw [eq]
    simpa using ((hasDerivAt_id z).const_mul M).sub (hd z).hasDerivAt
  have cv := convexOn_univ_of_deriv2_nonneg gd (fun z ↦ (h2 z).differentiableAt)
    (fun z ↦ by change 0 ≤ deriv (deriv g) z; rw [(h2 z).deriv]; exact sub_nonneg.mpr (hM z))
  have tg : g x+deriv g x*(y-x) ≤ g y := by
    rcases lt_trichotomy x y with h|rfl|h
    · have a := cv.deriv_le_slope (mem_univ x) (mem_univ y) h (gd x)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at a
      linarith
    · simp
    · have a := cv.slope_le_deriv (mem_univ y) (mem_univ x) h (gd x)
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at a
      linarith
  rw [(h1 x).deriv] at tg
  dsimp [g] at tg
  nlinarith

theorem nonnegative_function_deriv_sq_le {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hf : Differentiable ℝ f) (hd : Differentiable ℝ (deriv f))
    (h2 : ∀ x, deriv (deriv f) x ≤ M) (hn : ∀ x, 0 ≤ f x) (x : ℝ) :
    (deriv f x)^2 ≤ 2*M*f x := by
  let y := x-deriv f x/M
  have H := (hn y).trans (quadratic_tangent_upper_of_deriv2 hf hd h2 x y)
  have E : f x+deriv f x*(y-x)+M/2*(y-x)^2 = f x-(deriv f x)^2/(2*M) := by
    dsimp [y]
    field_simp [hM.ne']
    ring
  rw [E] at H
  have D : (deriv f x)^2/(2*M) ≤ f x := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 2*M)] at D
  exact D.trans_eq (by ring)

#print axioms nonnegative_function_deriv_sq_le
end WassersteinHarmonicMapUniqueness
