import MathProofs.WassersteinWeakSmoothMultiplier
import MathProofs.WassersteinEuclideanDirichletGraph

/-! Weak divergence determines a missing normal derivative from the
available tangential derivatives of the flux. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)
local notation "e" => EuclideanSpace.basisFun (Fin (d+1)) ℝ

theorem inner_gradient_sum (F : E) (ψ : E → ℝ) (x : E) :
    inner ℝ F (gradient ψ x) =
    ∑ j : Fin (d+1), F j * fderiv ℝ ψ x (e j) := by
  have h (j : Fin (d+1)) : fderiv ℝ ψ x (e j) = gradient ψ x j := by
    rw [← gradient_inner_eq_fderiv,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]
    simp
  simp_rw [h]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  apply Finset.sum_congr rfl
  intro i hi
  ring

set_option maxHeartbeats 1250000 in
theorem weak_normal_flux_of_tangential {U : Set E} (F : Lp E 2 ℒ)
    (weak : ∀ t : zeroDirichletGraph U, inner ℝ F t.val.2 = 0)
    (i : Fin (d+1)) {q : Fin d → Lp ℝ 2 ℒ}
    (tangent : ∀ j : Fin d, weakDirectionalDerivative ℒ U (e (i.succAbove j))
        (fun x => F x (i.succAbove j)) (⇑(q j))) :
    weakDirectionalDerivative ℒ U (e i) (fun x => F x i)
      (fun x => -(∑ j : Fin d, q j x)) := by
  intro ψ hs hc hU
  let test : zeroDirichletGraph U :=
    ⟨((smooth_test_l2 hs hc).toLp ψ,(smooth_gradient_l2 hs hc).toLp (gradient ψ)),
      subset_closure ⟨ψ,hs,hc,hU,rfl⟩⟩
  have hW := weak test
  rw [L2.inner_def] at hW
  have eq : (∫ x, inner ℝ (F x) (test.val.2 x) ∂ℒ) =
    ∫ x, ∑ j : Fin (d+1), F x j * fderiv ℝ ψ x (e j) ∂ℒ := by
    apply integral_congr_ae
    filter_upwards [(smooth_gradient_l2 hs hc).coeFn_toLp] with x hx
    change test.val.2 x = gradient ψ x at hx
    rw [hx,inner_gradient_sum]
  rw [eq] at hW
  have af (j : Fin (d+1)) : LocallyIntegrable (fun x : E => F x j) ℒ := by
    have m := (Lp.memLp F).inner_const (𝕜:=ℝ) (e j)
    rw [show (fun x => inner ℝ (F x) (e j)) = (fun x => F x j) by
      funext x; rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]; simp] at m
    exact m.locallyIntegrable (by norm_num)
  have ai (j : Fin (d+1)) : Integrable (fun x : E => F x j * fderiv ℝ ψ x (e j)) ℒ := by
    have ds := ((hs.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e j)))
    exact by simpa only [smul_eq_mul,mul_comm (F _ _)] using
      (af j).integrable_smul_left_of_hasCompactSupport ds (hc.fderiv_apply ℝ (e j))
  have qi (j : Fin d) : Integrable (fun x : E => q j x * ψ x) ℒ := by
    have m := (Lp.memLp (q j)).locallyIntegrable (by norm_num : (1:ENNReal) ≤ 2)
    exact by simpa only [smul_eq_mul,mul_comm (q j _)] using
      m.integrable_smul_left_of_hasCompactSupport hs.continuous hc
  rw [integral_finset_sum _ (fun j _ => ai j), Fin.sum_univ_succAbove _ i] at hW
  have tq (j : Fin d) : (∫ x, F x (i.succAbove j) * fderiv ℝ ψ x (e (i.succAbove j)) ∂ℒ) =
    -(∫ x, q j x * ψ x ∂ℒ) := tangent j ψ hs hc hU
  simp_rw [tq,Finset.sum_neg_distrib] at hW
  simp_rw [neg_mul,Finset.sum_mul,integral_neg,neg_neg]
  rw [integral_finset_sum _ (fun j _ => qi j)]
  linarith only [hW]

#print axioms weak_normal_flux_of_tangential
end
end WassersteinHarmonicMapUniqueness
