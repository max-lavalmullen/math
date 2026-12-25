import MathProofs.OrderValueHeterogeneousSure.Algebra
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- A stronger joint affine constraint from the stop-loss secant property.
It refines the old 3x+2y ≤ F(B) bound by the nonnegative slack B-μ-x. -/
theorem active_pair_strong_bound {F : ℝ → ℝ} (hF : StageShape F) {B c : ℝ}
    (c0 : 0 ≤ c) (cb : c ≤ B) (muB : F 0 ≤ B) (active : B ≤ F c) :
    B - F 0 + 2 * deficit F B c + 2 * surplus F B c ≤ F B := by
  let A := max c (F 0)
  have A0 : 0 ≤ A := c0.trans (le_max_left _ _)
  have AB : A ≤ B := max_le cb muB
  have actA : B ≤ F A := active.trans (hF.mono (le_max_left _ _))
  have muA : F 0 ≤ A := le_max_right _ _
  have B2 : B ≤ 2*A := by linarith only [actA,hF.upper A A0,muA]
  have putA := hF.put A B A0 AB
  have p := mul_nonneg (sub_nonneg.mpr B2) (sub_nonneg.mpr (show F A - F 0 ≤ A by linarith only [hF.upper A A0]))
  have h : F 0 + 2 * (F A - F 0) - (2*A-B) ≤ F B := by
    by_cases ha : A = 0
    · have hB : B = 0 := le_antisymm (by linarith) (A0.trans AB)
      rw [ha,hB]
      simp
    · have pos : 0 < A := lt_of_le_of_ne A0 (Ne.symm ha)
      by_contra! contra
      have q := mul_lt_mul_of_pos_left contra pos
      nlinarith only [p,putA,q]
  have mt := hF.mono (le_max_left c (F 0))
  dsimp [deficit,surplus]
  change B - F 0 + 2*(B-A) + 2*(F c-B) ≤ F B
  linarith only [h,mt]

#print axioms active_pair_strong_bound
end
end HeterogeneousSure
end OrderValue
