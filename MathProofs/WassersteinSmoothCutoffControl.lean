import MathProofs.WassersteinCutoffGlaeser

/-! Bounds on the actual cutoff directional derivatives. In particular
the second derivative of ε f² is bounded by a constant times ε f,
including on the zero set. -/
open Set Filter ContinuousLinearMap
open scoped ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def sourceDirectional (e : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x e

theorem sourceDirectional_smooth (e : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sourceDirectional e f) :=
  (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp (hf.fderiv_right (by simp))

theorem line_sourceDirectional (e x : E) {f : E → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (x+u • e)) (sourceDirectional e f (x+t • e)) t := by
  have H : HasDerivAt (fun u : ℝ ↦ x+u • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  exact ((hf _).hasFDerivAt.comp_hasDerivAt t H)

theorem nonnegative_smooth_cutoff_directional_controls (e : E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hC : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
    ∃ M : ℝ, 0 < M ∧ ∀ x,
      (sourceDirectional e f x)^2 ≤ 2*M*f x ∧
      |sourceDirectional e (sourceDirectional e f) x| ≤ M := by
  have hD₁ := sourceDirectional_smooth e hf
  have hD₂ := sourceDirectional_smooth e hD₁
  have c₁ : HasCompactSupport (sourceDirectional e f) := hC.fderiv_apply ℝ e
  have c₂ : HasCompactSupport (sourceDirectional e (sourceDirectional e f)) := c₁.fderiv_apply ℝ e
  obtain ⟨K,hK⟩ := c₂.exists_bound_of_continuous hD₂.continuous
  let M := max K 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have B (x : E) : |sourceDirectional e (sourceDirectional e f) x| ≤ M :=
    (Real.norm_eq_abs _ ▸ hK x).trans (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro x
  let g (t : ℝ) := f (x+t • e)
  have D (t : ℝ) := line_sourceDirectional e x (hf.differentiable (by simp)) t
  have d₁ : Differentiable ℝ g := fun t ↦ (D t).differentiableAt
  have eq : deriv g = fun t : ℝ ↦ sourceDirectional e f (x+t • e) :=
    funext fun t ↦ (D t).deriv
  have D₂ (t : ℝ) : HasDerivAt (deriv g) (sourceDirectional e (sourceDirectional e f) (x+t • e)) t := by
    rw [eq]
    exact line_sourceDirectional e x (hD₁.differentiable (by simp)) t
  have d₂ : Differentiable ℝ (deriv g) := fun t ↦ (D₂ t).differentiableAt
  have U (t : ℝ) : deriv (deriv g) t ≤ M := by
    rw [(D₂ t).deriv]
    exact (le_abs_self _).trans (B _)
  have h := nonnegative_function_deriv_sq_le hM d₁ d₂ U (fun t ↦ hn (x+t • e)) 0
  rw [eq] at h
  exact ⟨by simpa [g] using h,B x⟩

theorem squared_cutoff_directional (e : E) (ε : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    sourceDirectional e (fun x ↦ ε*(f x)^2) =
      fun x ↦ 2*ε*f x*sourceDirectional e f x := by
  funext x
  have H := (line_sourceDirectional e x
    ((contDiff_const.mul (hf.pow 2) : ContDiff ℝ ∞ (fun x ↦ ε*(f x)^2)).differentiable (by simp)) 0).deriv
  have K := (((line_sourceDirectional e x (hf.differentiable (by simp)) 0).pow 2).const_mul ε).deriv
  have T := H.symm.trans K
  simp [sourceDirectional] at T ⊢
  nlinarith

theorem squared_cutoff_second_directional (e : E) (ε : ℝ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    sourceDirectional e (sourceDirectional e (fun x ↦ ε*(f x)^2)) =
      fun x ↦ 2*ε*((sourceDirectional e f x)^2 + f x*sourceDirectional e (sourceDirectional e f) x) := by
  rw [squared_cutoff_directional e ε hf]
  funext x
  let D := sourceDirectional e f
  have H := (line_sourceDirectional e x (((contDiff_const.mul hf : ContDiff ℝ ∞ (fun x ↦ 2*ε*f x)).mul
    (sourceDirectional_smooth e hf)).differentiable (by simp)) 0).deriv
  have K := (((line_sourceDirectional e x (hf.differentiable (by simp)) 0).const_mul (2*ε)).mul
    (line_sourceDirectional e x ((sourceDirectional_smooth e hf).differentiable (by simp)) 0)).deriv
  have T := H.symm.trans K
  simp [sourceDirectional] at T ⊢
  nlinarith

theorem squared_cutoff_second_directional_bound (e : E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hC : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ x,
      |sourceDirectional e (sourceDirectional e (fun x ↦ ε*(f x)^2)) x| ≤ 6*ε*M*f x := by
  obtain ⟨M,hM,H⟩ := nonnegative_smooth_cutoff_directional_controls e hf hC hn
  refine ⟨M,hM,?_⟩
  intro ε hε x
  rw [squared_cutoff_second_directional e ε hf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*ε)]
  have p := abs_add_le ((sourceDirectional e f x)^2)
    (f x*sourceDirectional e (sourceDirectional e f) x)
  simp only [abs_of_nonneg (sq_nonneg (sourceDirectional e f x)),abs_mul,abs_of_nonneg (hn x)] at p
  have B := mul_le_mul_of_nonneg_left (H x).2 (hn x)
  have e₁ : |(sourceDirectional e f x)^2 + f x*sourceDirectional e (sourceDirectional e f) x| ≤ 3*M*f x :=
    p.trans (by linarith [(H x).1])
  exact (mul_le_mul_of_nonneg_left e₁ (by positivity : 0 ≤ 2*ε)).trans_eq (by ring)

#print axioms nonnegative_smooth_cutoff_directional_controls
#print axioms squared_cutoff_second_directional_bound
end
end WassersteinHarmonicMapUniqueness
