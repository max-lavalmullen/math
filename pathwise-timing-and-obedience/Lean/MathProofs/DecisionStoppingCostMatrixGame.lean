import MathProofs.DecisionStoppingPathwiseTransfer
import MathProofs.DecisionStoppingPayoffCapWitness

namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset
variable {I D : Type*} [Fintype I] [Nonempty I] [Fintype D] [Nonempty D]

/-- Exact finite matrix saddle for arbitrary real column losses. -/
theorem cost_matrix_saddle (m : I → D → ℝ) :
    ∃ (g : ℝ) (α : I → ℝ) (q : D → ℝ),
      (∀ j, 0 ≤ α j) ∧ (∑ j, α j) = 1 ∧
      (∀ d, 0 ≤ q d) ∧ (∑ d, q d) = 1 ∧
      (∀ d, ∑ j, α j * m j d ≤ g) ∧
      (∀ j, g ≤ ∑ d, q d * m j d) := by
  obtain ⟨g,q,j,QN,QT,LO,_,H⟩ :=
    DecisionStoppingGeneralPayoff.posterior_cap_attained (fun d j => m j d)
  obtain ⟨α,AN,AT,UP⟩ :=
    (DecisionStoppingGeneralPayoff.posterior_cap_iff_blind (fun d j => m j d) g).1 H
  exact ⟨g,α,q,AN,AT,QN,QT,UP,LO⟩

theorem matrix_mix_upper (m : I → D → ℝ) (α : I → ℝ) (q : D → ℝ)
    (QN : ∀ d, 0 ≤ q d) (QT : ∑ d, q d = 1) (g : ℝ)
    (UP : ∀ d, ∑ j, α j * m j d ≤ g) :
    ∑ j, α j * ∑ d, q d * m j d ≤ g := by
  calc
    _ = ∑ d, q d * ∑ j, α j * m j d := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ ∑ d, q d * g := sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (UP d) (QN d)
    _ = g := by rw [← sum_mul, QT, one_mul]

theorem matrix_mix_lower (m : I → D → ℝ) (α : I → ℝ) (q : D → ℝ)
    (AN : ∀ j, 0 ≤ α j) (AT : ∑ j, α j = 1) (g : ℝ)
    (LO : ∀ j, g ≤ ∑ d, q d * m j d) :
    g ≤ ∑ j, α j * ∑ d, q d * m j d := by
  calc
    g = ∑ j, α j * g := by rw [← sum_mul, AT, one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (LO j) (AN j)

#print axioms cost_matrix_saddle
#print axioms matrix_mix_upper
#print axioms matrix_mix_lower
end
end DecisionStoppingPathwiseTransfer
