import MathProofs.WassersteinEuclideanWeakPoisson
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Distributional mixed derivatives commute for the actual Dirichlet
gradient, without assuming any pointwise second derivative. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)

theorem smooth_test_mixed_derivative {ψ : E → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (x a b : E) :
    fderiv ℝ (fun y => fderiv ℝ ψ y a) x b =
      fderiv ℝ (fun y => fderiv ℝ ψ y b) x a := by
  have hs2 : ContDiff ℝ 2 ψ := (contDiff_infty.mp hs) 2
  have der : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hs2.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiable le_rfl x
  have H (e v : E) : fderiv ℝ (fun y => fderiv ℝ ψ y e) x v =
      fderiv ℝ (fderiv ℝ ψ) x v e := by
    let T := ContinuousLinearMap.apply ℝ ℝ e
    exact congrArg (fun A : E →L[ℝ] ℝ => A v) (T.hasFDerivAt.comp x der.hasFDerivAt).fderiv
  rw [H,H]
  exact (hs2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq b a

theorem weak_mixed_derivative_of_dirichlet {Ω U : Set E} (v : zeroDirichletGraph Ω)
    (a b : E) {q : E → ℝ}
    (w : weakDirectionalDerivative ℒ U a (fun x => inner ℝ (v.val.2 x) b) q) :
    weakDirectionalDerivative ℒ U b (fun x => inner ℝ (v.val.2 x) a) q := by
  intro ψ hs hc hU
  let da (x : E) := fderiv ℝ ψ x a
  let db (x : E) := fderiv ℝ ψ x b
  have s (e : E) : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x e) :=
    (hs.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiff_const
  have h0 := dirichletGraph_actual_weak_gradient v a db (s b) (hc.fderiv_apply ℝ b) (subset_univ _)
  have h1 := dirichletGraph_actual_weak_gradient v b da (s a) (hc.fderiv_apply ℝ a) (subset_univ _)
  have hm : (fun x => fderiv ℝ db x a) = (fun x => fderiv ℝ da x b) :=
    funext fun x => smooth_test_mixed_derivative hs x b a
  change (∫ x, v.val.1 x * fderiv ℝ db x a ∂ℒ) = -(∫ x, inner ℝ (v.val.2 x) a * db x ∂ℒ) at h0
  change (∫ x, v.val.1 x * fderiv ℝ da x b ∂ℒ) = -(∫ x, inner ℝ (v.val.2 x) b * da x ∂ℒ) at h1
  have hm' (x : E) : fderiv ℝ db x a = fderiv ℝ da x b := congrFun hm x
  simp_rw [hm'] at h0
  have eq := neg_inj.mp (h0.symm.trans h1)
  exact eq.trans (w ψ hs hc hU)

#print axioms weak_mixed_derivative_of_dirichlet
end
end WassersteinHarmonicMapUniqueness
