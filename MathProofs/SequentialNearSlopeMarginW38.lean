import MathProofs.SequentialGaussianMovableShoulders

/-! Upgrade a pointwise near-zero slope certificate to a whole interval
when the actual Gaussian curvature is positive there. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem near_slope_margin_from_endpoint_w38 {a c k b w : ℝ}
    (ha : a ∈ Icc (0:ℝ) c) (hw : w ∈ Ioo 0 1)
    (hC : ∀ t ∈ Ioo (0:ℝ) c, 0 < integratedSaddleJet 2 t b w)
    (hS : integratedSaddleJet 1 c b w < k) :
    integratedSaddleJet 1 a b w < k := by
  have hD : Differentiable ℝ (deriv (fun x ↦ J x b w)) :=
    fun x ↦ (hasDerivAt_deriv_J_eval x b w hw).differentiableAt
  have hM : StrictMonoOn (deriv (fun x ↦ J x b w)) (Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 c) hD.continuous.continuousOn
    intro t ht
    rw [(hasDerivAt_deriv_J_eval t b w hw).deriv]
    exact hC t (by simpa [interior_Icc] using ht)
  have h := hM.monotoneOn ha ⟨ha.1.trans ha.2,le_rfl⟩ ha.2
  rw [(hasDerivAt_J_eval a b w hw).deriv,(hasDerivAt_J_eval c b w hw).deriv] at h
  exact h.trans_lt hS

#print axioms near_slope_margin_from_endpoint_w38
end
end MathProofs.SequentialRobustLearning
