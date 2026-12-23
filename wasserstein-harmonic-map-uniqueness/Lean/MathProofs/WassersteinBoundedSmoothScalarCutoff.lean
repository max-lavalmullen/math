import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue

/-! A bounded smooth truncation that leaves a neighborhood of the entire
essential trace range unchanged, including its endpoints and derivative. -/
open Filter Set
open scoped Topology ContDiff NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

theorem bounded_smooth_identity_cutoff {M : ℝ} (hM : 0 ≤ M) :
    ∃ (q : ℝ → ℝ) (D : ℝ≥0), ContDiff ℝ ∞ q ∧ q 0 = 0 ∧
      HasCompactSupport q ∧ (∀ x, ‖q x‖ ≤ M+1) ∧
      (∀ x, ‖deriv q x‖ ≤ D) ∧ LipschitzWith D q ∧
      ∀ x, ‖x‖ ≤ M → q x = x ∧ deriv q x = 1 := by
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨M+1/2,M+1,by linarith,by linarith⟩
  let q : ℝ → ℝ := fun x ↦ x * χ x
  have cq : ContDiff ℝ ∞ q := contDiff_id.mul χ.contDiff
  have hc : HasCompactSupport q := χ.hasCompactSupport.mul_left (f := fun x : ℝ ↦ x)
  obtain ⟨C,hC⟩ := hc.deriv.exists_bound_of_continuous (cq.continuous_deriv (by simp))
  let D : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC 0)⟩
  have lip : LipschitzWith D q :=
    lipschitzWith_of_nnnorm_deriv_le (cq.differentiable (by simp))
      (fun x ↦ show ‖deriv q x‖ ≤ C from hC x)
  refine ⟨q,D,cq,zero_mul _,hc,?_,hC,lip,?_⟩
  · intro x
    have de : dist x (0:ℝ) = ‖x‖ := dist_zero_right x
    by_cases hx : ‖x‖ ≤ M+1
    · rw [show q x = x * χ x from rfl, norm_mul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_right (norm_nonneg _) χ.le_one).trans hx
    · have h0 : χ x = 0 := χ.zero_of_le_dist (by dsimp [χ]; rw [de]; exact (lt_of_not_ge hx).le)
      simp [q,h0,show 0 ≤ M+1 by linarith]
  · intro x hx
    have hb : x ∈ Metric.ball (0:ℝ) χ.rIn := by
      rw [Metric.mem_ball,dist_zero_right]
      change ‖x‖ < M+1/2
      linarith
    have E : q =ᶠ[𝓝 x] id := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hb] with y hy
      simp [q,show χ y = 1 from hy]
    exact ⟨E.eq_of_nhds,((hasDerivAt_id x).congr_of_eventuallyEq E).deriv⟩

#print axioms bounded_smooth_identity_cutoff
end
end WassersteinHarmonicMapUniqueness
