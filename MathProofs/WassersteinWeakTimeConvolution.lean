import MathProofs.WassersteinLineWeakTimeTest
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Time smoothing of an L¹ weak observable continuity equation has
the exact smoothed flux as its classical derivative. -/
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem smoothed_time_moment_derivative {s : ℝ}
    {M F : ℝ → ℝ} (iM : IntegrableOn M (Ioc 0 s))
    (weak : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ 0 = 0 → ψ s = 0 →
      (∫ u in Ioc 0 s, M u * deriv ψ u) = -(∫ u in Ioc 0 s, F u * ψ u))
    {η : ℝ → ℝ} (ηs : ContDiff ℝ 1 η) (ηc : HasCompactSupport η)
    {t : ℝ} (h0 : η t = 0) (h1 : η (t-s) = 0) :
    HasDerivAt (fun x ↦ ∫ u in Ioc 0 s, η (x-u)*M u)
      (∫ u in Ioc 0 s, η (t-u)*F u) t := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 s)
  let g (x u : ℝ) := η (x-u)*M u
  let D (x u : ℝ) := deriv η (x-u)*M u
  have cd := ηs.continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := ηs.continuous.bounded_above_of_compact_support ηc
  obtain ⟨L,hL⟩ := cd.bounded_above_of_compact_support ηc.deriv
  have iG (x : ℝ) : Integrable (g x) ν :=
    iM.bdd_mul ((ηs.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      ⟨C,fun u ↦ hC (x-u)⟩
  have mD : AEStronglyMeasurable (D t) ν :=
    ((cd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul iM.aestronglyMeasurable)
  have bD (x u : ℝ) : ‖D x u‖ ≤ max L 0 * ‖M u‖ := by
    rw [show D x u = _ from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right ((hL (x-u)).trans (le_max_left _ _)) (norm_nonneg _)
  have hd (x u : ℝ) : HasDerivAt (fun r ↦ g r u) (D x u) x :=
    ((((ηs.differentiable (by simp) (x-u)).hasDerivAt).comp x
      ((hasDerivAt_id x).sub_const u)).mul_const (M u)) |>.congr_deriv (by simp [D])
  have deriv0 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ν) (F:=g) (F':=D)
    (x₀:=t) (ε:=1) (bound:=fun u ↦ max L 0 * ‖M u‖) one_pos
    (Eventually.of_forall (fun x ↦ (iG x).aestronglyMeasurable))
    (iG t) mD (ae_of_all _ (fun u x _ ↦ bD x u)) (iM.norm.const_mul _)
    (ae_of_all _ (fun u x _ ↦ hd x u))).2
  let ψ (u : ℝ) := η (t-u)
  have ψs : ContDiff ℝ 1 ψ := ηs.comp (contDiff_const.sub contDiff_id)
  have ψd (u : ℝ) : deriv ψ u = -deriv η (t-u) := by
    have h := ((ηs.differentiable (by simp) (t-u)).hasDerivAt.comp u
      ((hasDerivAt_id u).const_sub t)).deriv
    simpa [ψ] using h
  have w := weak ψ ψs (by simpa [ψ] using h0) h1
  simp_rw [ψd] at w
  simp_rw [show ∀ u, M u * -deriv η (t-u) = -(D t u) from fun u ↦ by dsimp [D]; ring,
    show ∀ u, F u * ψ u = η (t-u)*F u from fun u ↦ by simp [ψ,mul_comm]] at w
  rw [integral_neg,neg_inj] at w
  exact deriv0.congr_deriv w

#print axioms smoothed_time_moment_derivative
end
end WassersteinHarmonicMapUniqueness
