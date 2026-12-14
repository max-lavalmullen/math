import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import MathProofs.WassersteinRellichEuclideanSplit

/-! Uniform approximation by ambient smooth tests with controlled
support in a slightly larger cap. This is used to pass from smooth
Green flux tests to continuous tests on a compact chart. -/
open Set Filter Metric
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

theorem continuous_smooth_approx_in_nested_balls {f : E → ℝ} (fC : Continuous f)
    (y : E) {r R ε : ℝ} (r0 : 0 < r) (rR : r < R) (ε0 : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ closedBall y R ∧
      ∀ x ∈ closedBall y r, |g x-f x| ≤ ε := by
  let K := closedBall y r
  have cK : IsCompact K := isCompact_closedBall _ _
  have U : UniformContinuousOn f (cthickening 1 K) :=
    cK.cthickening.uniformContinuousOn_of_continuous fC.continuousOn
  obtain ⟨δ,δ0,A⟩ := Metric.uniformContinuousOn_iff.mp U ε ε0
  obtain ⟨h,hs,H⟩ := fC.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min one_pos δ0)
  let b : ContDiffBump y := ⟨r,R,r0,rR⟩
  let g (x : E) := b x*h x
  have gc : HasCompactSupport g := b.hasCompactSupport.mul_right
  refine ⟨g,b.contDiff.mul hs,gc,?_,?_⟩
  · have q : tsupport g ⊆ tsupport b := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      have bx : x ∈ Function.support b := by
        by_contra! H0
        exact hx (by simp [g,Function.notMem_support.mp H0])
      exact subset_tsupport _ bx
    exact q.trans (by rw [b.tsupport_eq])
  · intro x hx
    change |b x*h x-f x| ≤ ε
    rw [b.one_of_mem_closedBall hx,one_mul,← Real.dist_eq]
    apply H x ε
    intro z hz
    rw [mem_ball,lt_min_iff] at hz
    exact (A z (mem_cthickening_of_dist_le _ x _ _ hx hz.1.le) x
      (self_subset_cthickening _ hx) hz.2).le

#print axioms continuous_smooth_approx_in_nested_balls
end
end WassersteinHarmonicMapUniqueness
