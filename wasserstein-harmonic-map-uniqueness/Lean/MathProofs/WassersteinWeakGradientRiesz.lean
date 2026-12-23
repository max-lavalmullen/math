import MathProofs.WassersteinBoundedTestRiesz
import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinWeakDerivativeMollification

/-! The exact compactly supported test space for distributional derivatives
on an open subset, with a quantitative Riesz realization on that subset. -/
open MeasureTheory Set Filter
open scoped ENNReal ContDiff InnerProductSpace Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

def localSmoothTests (Ω : Set E) : Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  zero_mem' := by
    exact ⟨contDiff_const, HasCompactSupport.zero, by change tsupport (0 : E → ℝ) ⊆ Ω; simp [tsupport]⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      tsupport_add.subset.trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := by
    intro a f hf
    have hsm : ContDiff ℝ ∞ (a • f) := hf.1.const_smul a
    exact ⟨hsm, hf.2.1.smul_left (f := fun _ ↦ a),
      (tsupport_smul_subset_right (fun _ ↦ a) f).trans hf.2.2⟩

theorem localSmoothTests_memLp (Ω : Set E) (ψ : localSmoothTests Ω) :
    MemLp ψ.val 2 ℒ := by
  exact smooth_test_l2 ψ.property.1 ψ.property.2.1

def localSmoothTestsLp (Ω : Set E) : localSmoothTests Ω →ₗ[ℝ] Lp ℝ 2 ℒ where
  toFun ψ := (localSmoothTests_memLp Ω ψ).toLp ψ.val
  map_add' ψ χ := ((localSmoothTests_memLp Ω ψ).toLp_add (localSmoothTests_memLp Ω χ))
  map_smul' a ψ := MemLp.toLp_const_smul a (localSmoothTests_memLp Ω ψ)

theorem localSmoothTests_fderiv_memLp (Ω : Set E) (z : E) (ψ : localSmoothTests Ω) :
    MemLp (fun x ↦ fderiv ℝ ψ.val x z) 2 ℒ :=
  ((ψ.property.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    |>.memLp_of_hasCompactSupport (ψ.property.2.1.fderiv_apply ℝ z)

def localDerivFunctional (Ω : Set E) (f : E → ℝ) (mf : MemLp f 2 ℒ) (z : E) :
    localSmoothTests Ω →ₗ[ℝ] ℝ where
  toFun ψ := -(∫ x, f x * fderiv ℝ ψ.val x z)
  map_add' ψ χ := by
    have di (u : localSmoothTests Ω) : Differentiable ℝ u.val :=
      u.property.1.differentiable (by simp)
    have ig (u : localSmoothTests Ω) : Integrable (fun x ↦ f x * fderiv ℝ u.val x z) ℒ := by
      have P : MemLp (fun x ↦ f x * fderiv ℝ u.val x z) 1 ℒ :=
        (localSmoothTests_fderiv_memLp Ω z u).mul' mf
      exact memLp_one_iff_integrable.mp P
    change -(∫ x, f x * fderiv ℝ (ψ.val+χ.val) x z) = _
    have H (x : E) : fderiv ℝ (ψ.val+χ.val) x z =
      fderiv ℝ ψ.val x z + fderiv ℝ χ.val x z := by
      rw [fderiv_add (di ψ x) (di χ x), ContinuousLinearMap.add_apply]
    rw [show (fun x ↦ f x * fderiv ℝ (ψ.val+χ.val) x z) =
      (fun x ↦ f x * fderiv ℝ ψ.val x z + f x * fderiv ℝ χ.val x z) from
      funext (fun x ↦ by rw [H, mul_add]), integral_add (ig ψ) (ig χ)]
    ring
  map_smul' a ψ := by
    have di : Differentiable ℝ ψ.val := ψ.property.1.differentiable (by simp)
    change -(∫ x, f x * fderiv ℝ (a • ψ.val) x z) = a * _
    have H (x : E) : fderiv ℝ (a • ψ.val) x z = a * fderiv ℝ ψ.val x z := by
      rw [fderiv_const_smul (di x), ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [show (fun x ↦ f x * fderiv ℝ (a • ψ.val) x z) =
      (fun x ↦ a * (f x * fderiv ℝ ψ.val x z)) from
      funext (fun x ↦ by rw [H]; ring), integral_const_mul]
    ring

theorem weak_direction_of_bounded_test (Ω : Set E) {f : E → ℝ} (mf : MemLp f 2 ℒ) (z : E)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ψ : localSmoothTests Ω,
      ‖∫ x, f x * fderiv ℝ ψ.val x z‖ ≤ C * ‖localSmoothTestsLp Ω ψ‖) :
    ∃ g : Lp ℝ 2 ℒ, ‖g‖ ≤ C ∧ weakDirectionalDerivative ℒ Ω z f (⇑g) := by
  obtain ⟨g, bg, eq⟩ := bounded_test_riesz (localSmoothTestsLp Ω)
    (localDerivFunctional Ω f mf z) hC (by
      intro ψ
      simpa only [localDerivFunctional, LinearMap.coe_mk, AddHom.coe_mk, norm_neg] using h ψ)
  refine ⟨g, bg, ?_⟩
  intro ψ sm cp ct
  let u : localSmoothTests Ω := ⟨ψ,sm,cp,ct⟩
  have Q := eq u
  change inner ℝ g ((localSmoothTests_memLp Ω u).toLp ψ) =
    -(∫ x, f x * fderiv ℝ ψ x z) at Q
  rw [L2.inner_def] at Q
  have eqi : (∫ x, inner ℝ (g x) ((localSmoothTests_memLp Ω u).toLp ψ x)) =
    ∫ x, g x * ψ x := by
    apply integral_congr_ae
    filter_upwards [(localSmoothTests_memLp Ω u).coeFn_toLp] with x hx
    change (localSmoothTests_memLp Ω u).toLp ψ x = ψ x at hx
    simp [hx, RCLike.inner_apply, mul_comm]
  rw [eqi] at Q
  linarith

#print axioms weak_direction_of_bounded_test
end
end WassersteinHarmonicMapUniqueness
