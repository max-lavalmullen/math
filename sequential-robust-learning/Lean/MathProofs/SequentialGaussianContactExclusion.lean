import MathProofs.SequentialGaussianHalfLine

/-! Exclusion of every third contact from the four precise kinds of
certificate inequalities. No numerical inequality is postulated as an axiom. -/
open scoped Topology
open Set Filter MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1000000

theorem strict_local_max_of_zero_slope_and_negative_curvature {f : ℝ → ℝ} {l r b : ℝ}
    (hb : b ∈ Icc l r) (hF : Differentiable ℝ f) (hD : ContinuousOn (deriv f) (Icc l r))
    (hdd : ∀ a ∈ Ioo l r, deriv (deriv f) a < 0) (hs : deriv f b = 0) :
    ∀ a ∈ Icc l r, a ≠ b → f a < f b := by
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc l r) hD
    (fun x hx ↦ hdd x (by simpa [interior_Icc] using hx))
  intro a ha hab
  rcases lt_or_gt_of_ne hab with h | h
  · have hI : Icc a b ⊆ Icc l r := Icc_subset_Icc ha.1 hb.2
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hF.continuous.continuousOn _ ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
    intro x hx
    have hx' : x ∈ Ioo a b := by simpa [interior_Icc] using hx
    have h0 := hanti (hI ⟨hx'.1.le,hx'.2.le⟩) hb hx'.2
    simpa only [hs] using h0
  · have hI : Icc b a ⊆ Icc l r := Icc_subset_Icc hb.1 ha.2
    apply strictAntiOn_of_deriv_neg (convex_Icc b a) hF.continuous.continuousOn _ ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h
    intro x hx
    have hx' : x ∈ Ioo b a := by simpa [interior_Icc] using hx
    have h0 := hanti hb (hI ⟨hx'.1.le,hx'.2.le⟩) hx'.1
    simpa only [hs] using h0

theorem gaussian_no_third_contact_from_bounds {b w L : ℝ}
    (hb : b ∈ Icc (18/10:ℝ) (27/10)) (hw : w ∈ Ioo 0 1) (hR : rootEquations b w)
    (h0 : L ≤ J 0 b w)
    (hNear : ∀ a ∈ Ioc (0:ℝ) (1/5), integratedSaddleJet 1 a b w < 0)
    (hCurv : ∀ a ∈ Ioo (18/10:ℝ) (27/10), integratedSaddleJet 2 a b w < 0)
    (hFar : ∀ a ∈ (Icc (1/5:ℝ) (18/10)) ∪ (Icc (27/10:ℝ) (11/2)), J a b w < L)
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
  intro a ha hn hnb
  by_cases h₁ : a ≤ 1/5
  · exact hStrict ⟨le_rfl,by norm_num⟩ ⟨ha,h₁⟩ (lt_of_le_of_ne ha (Ne.symm hn))
  by_cases h₂ : a < 18/10
  · apply lt_of_lt_of_le (hFar a (Or.inl ⟨le_of_not_ge h₁,h₂.le⟩)) h0
  by_cases h₃ : a ≤ 27/10
  · rw [←hR.1]
    refine strict_local_max_of_zero_slope_and_negative_curvature hb hF hD.continuous.continuousOn ?_ hR.2
      a ⟨le_of_not_gt h₂,h₃⟩ hnb
    intro t ht
    rw [(hasDerivAt_deriv_J_eval t b w hw).deriv]
    exact hCurv t ht
  by_cases h₄ : a ≤ 11/2
  · exact lt_of_lt_of_le (hFar a (Or.inr ⟨le_of_not_ge h₃,h₄⟩)) h0
  · exact (((J_le_saddleStateError a b w hw).trans
      (saddleStateError_antitone (le_of_not_ge h₄) ((by norm_num : (0:ℝ) ≤ 18/10).trans hb.1) hw)).trans_lt hTail).trans_le h0

#print axioms gaussian_no_third_contact_from_bounds
end
end MathProofs.SequentialRobustLearning
