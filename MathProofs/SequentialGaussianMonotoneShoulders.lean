import MathProofs.SequentialGaussianContactExclusion

/-! A second sufficient certificate for the same global strict contact
geometry. Instead of requiring tiny absolute risk margins just outside
the curvature interval, check the natural one-sided slope there. -/
open Set
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1100000

theorem gaussian_contact_exclusion_of_monotone_shoulders {b w L M N : ℝ}
    (hb : b ∈ Icc (18/10:ℝ) (27/10)) (hw : w ∈ Ioo 0 1) (hR : rootEquations b w)
    (hM : 1/5 ≤ M) (hM' : M ≤ 18/10)
    (hN : 27/10 ≤ N) (hN' : N ≤ 11/2)
    (h0 : L ≤ J 0 b w)
    (hNear : ∀ a ∈ Ioc (0:ℝ) (1/5), integratedSaddleJet 1 a b w < 0)
    (hCurv : ∀ a ∈ Ioo (18/10:ℝ) (27/10), integratedSaddleJet 2 a b w < 0)
    (hLeft : ∀ a ∈ Ioo M (18/10), 0 < integratedSaddleJet 1 a b w)
    (hRight : ∀ a ∈ Ioo (27/10:ℝ) N, integratedSaddleJet 1 a b w < 0)
    (hFar : ∀ a ∈ (Icc (1/5:ℝ) M) ∪ (Icc N (11/2)), J a b w < L)
    (hTail : saddleStateError (11/2) b w < L) :
    ∀ a ≥ 0, a ≠ 0 → a ≠ b → J a b w < J 0 b w := by
  have hF : Differentiable ℝ (fun a ↦ J a b w) :=
    fun a ↦ (hasDerivAt_J_eval a b w hw).differentiableAt
  have hD : Differentiable ℝ (deriv (fun a ↦ J a b w)) :=
    fun a ↦ (hasDerivAt_deriv_J_eval a b w hw).differentiableAt
  have hStrict : StrictAntiOn (fun a ↦ J a b w) (Icc 0 (1/5)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 (1/5)) hF.continuous.continuousOn
    intro a ha
    have ha' : a ∈ Ioo (0:ℝ) (1/5) := by simpa [interior_Icc] using ha
    rw [(hasDerivAt_J_eval a b w hw).deriv]
    exact hNear a ⟨ha'.1,ha'.2.le⟩
  have hIn (a : ℝ) (ha : a ∈ Icc (18/10:ℝ) (27/10)) (han : a ≠ b) :
      J a b w < J 0 b w := by
    rw [←hR.1]
    refine strict_local_max_of_zero_slope_and_negative_curvature hb hF hD.continuous.continuousOn
      ?_ hR.2 a ha han
    intro t ht
    rw [(hasDerivAt_deriv_J_eval t b w hw).deriv]
    exact hCurv t ht
  have hIn' (a : ℝ) (ha : a ∈ Icc (18/10:ℝ) (27/10)) : J a b w ≤ J 0 b w := by
    by_cases h : a = b
    · simpa [h] using hR.1.le
    · exact (hIn a ha h).le
  have hL : StrictMonoOn (fun a ↦ J a b w) (Icc M (18/10)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc M (18/10)) hF.continuous.continuousOn
    intro a ha
    rw [(hasDerivAt_J_eval a b w hw).deriv]
    exact hLeft a (by simpa [interior_Icc] using ha)
  have hNmon : StrictAntiOn (fun a ↦ J a b w) (Icc (27/10) N) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (27/10) N) hF.continuous.continuousOn
    intro a ha
    rw [(hasDerivAt_J_eval a b w hw).deriv]
    exact hRight a (by simpa [interior_Icc] using ha)
  intro a ha hne hnb
  by_cases ha1 : a ≤ 1/5
  · exact hStrict ⟨le_rfl,by norm_num⟩ ⟨ha,ha1⟩ (lt_of_le_of_ne ha hne.symm)
  by_cases ha2 : a ≤ M
  · exact (hFar a (Or.inl ⟨le_of_not_ge ha1,ha2⟩)).trans_le h0
  by_cases ha3 : a < 18/10
  · exact (hL ⟨le_of_not_ge ha2,ha3.le⟩ ⟨hM',le_rfl⟩ ha3).trans_le
      (hIn' _ ⟨le_rfl,by norm_num⟩)
  by_cases ha4 : a ≤ 27/10
  · exact hIn a ⟨le_of_not_gt ha3,ha4⟩ hnb
  by_cases ha5 : a ≤ N
  · exact (hNmon ⟨le_rfl,hN⟩ ⟨le_of_not_ge ha4,ha5⟩ (lt_of_not_ge ha4)).trans_le
      (hIn' _ ⟨by norm_num,le_rfl⟩)
  by_cases ha6 : a ≤ 11/2
  · exact (hFar a (Or.inr ⟨le_of_not_ge ha5,ha6⟩)).trans_le h0
  · have H := (J_le_saddleStateError a b w hw).trans
      (saddleStateError_antitone (le_of_not_ge ha6) ((by norm_num : (0:ℝ) ≤ 18/10).trans hb.1) hw)
    exact (H.trans_lt hTail).trans_le h0

#print axioms gaussian_contact_exclusion_of_monotone_shoulders
end
end MathProofs.SequentialRobustLearning
