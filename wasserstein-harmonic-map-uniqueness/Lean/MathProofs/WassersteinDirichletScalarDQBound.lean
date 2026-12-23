import MathProofs.WassersteinEuclideanDirichletGraph
import MathProofs.WassersteinDirectionalSobolevLimit
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Uniform scalar difference-quotient bounds on the actual Dirichlet
graph, used to control the cutoff term in the tangential estimate. -/
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d
local notation "ℒ" => (volume : Measure E)
local notation "U" => (Lp ℝ 2 ℒ)
local notation "V" => (Lp E 2 ℒ)

set_option maxHeartbeats 1300000 in
theorem zeroDirichletGraph_scalarDQ_norm {G : Set E} (u : zeroDirichletGraph G)
    (z : E) (t : ℝ) (ht : t ≠ 0) :
    ‖scalarDQLp t z u.val.1‖ ≤ ‖z‖ * ‖u.val.2‖ := by
  let S : Set (U × V) := {a | ‖scalarDQLp t z a.1‖ ≤ ‖z‖ * ‖a.2‖}
  have hS : IsClosed S := isClosed_le ((continuous_scalarDQLp t z).comp continuous_fst).norm
    (continuous_const.mul continuous_snd.norm)
  have hm : (smoothScalarGradientGraph G : Set (U × V)) ⊆ S := by
    rintro _ ⟨f,hf,hfc,_,rfl⟩
    let p := (smooth_gradient_l2 hf hfc).toLp (gradient f)
    let H := (innerSL ℝ z).compLpL 2 ℒ p
    have mi : MemLp (fun x => fderiv ℝ f x z) 2 ℒ :=
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hfc.fderiv_apply ℝ z)
    have eq : mi.toLp _ = H := by
      apply Lp.ext
      filter_upwards [mi.coeFn_toLp, (innerSL ℝ z).coeFn_compLpL p,
        (smooth_gradient_l2 hf hfc).coeFn_toLp] with x hx hy hz
      change H x = _ at hy
      change p x = _ at hz
      rw [hx,hy,hz,← gradient_inner_eq_fderiv,innerSL_apply,real_inner_comm]
    change ‖scalarDQLp t z ((smooth_test_l2 hf hfc).toLp f)‖ ≤ ‖z‖ * ‖p‖
    refine (scalarDQLp_smooth_bound (hf.of_le (by simp)) (smooth_test_l2 hf hfc) z mi t ht).trans ?_
    rw [eq]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(innerSL ℝ z).coeFn_compLpL p] with x hx
    change ‖H x‖ ≤ _
    rw [hx,innerSL_apply]
    exact norm_inner_le_norm _ _
  exact closure_minimal hm hS u.property

#print axioms zeroDirichletGraph_scalarDQ_norm
end
end WassersteinHarmonicMapUniqueness
