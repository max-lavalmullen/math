import MathProofs.DecisionStoppingTimingActual
namespace DecisionStoppingTiming
open Finset
noncomputable section

def randomizedPay (a b a' b' z k c:ℝ) (π:Fin 6×Fin 6→ℝ):ℝ :=
  ∑ ij,π ij*(cellPay a b (k-z) c ij.1+cellPay a' b' z c ij.2)

/-- The pure saddle upper guarantee also holds for any private
randomization over full contingent plans. -/
theorem mixed_upper (a b a' b' z k c V:ℝ) (π:Fin 6×Fin 6→ℝ)
    (P:∀ ij,0 ≤ π ij) (T:∑ ij,π ij=1)
    (H:∀ i j,cellPay a b (k-z) c i+cellPay a' b' z c j ≤ V):
    randomizedPay a b a' b' z k c π ≤ V := by
  unfold randomizedPay
  calc
    _ ≤ ∑ ij,π ij*V:=sum_le_sum fun ij _=>mul_le_mul_of_nonneg_left (H ij.1 ij.2) (P ij)
    _ = V:=by rw [←sum_mul,T,one_mul]

/-- Sharp 1/8 advantage against the best unconditional marginal choice,
with an asymmetric prior and perfectly revealing delayed signal.
The general upper bound requires a separate zero-cost least-favorable
coupling result; this theorem is the exact witness, not that claim. -/
theorem eighth_witness :
    (∀ v₀ v₁:ℝ,couplingValid (3/4) (1/2) 0 v₀ →
      couplingValid (1/4) 0 (1/4) v₁ →
      (7:ℝ)/8 ≤ cellPay (1/4) (1/4) ((1:ℝ)/4-(v₁-v₀)) (1/4) 4+
         cellPay (1/2) 0 (v₁-v₀) (1/4) 0) ∧
    (∃ v₀ v₁:ℝ,couplingValid (3/4) (1/2) 0 v₀ ∧ couplingValid (1/4) 0 (1/4) v₁ ∧
      ∀ i j:Fin 6,cellPay (1/4) (1/4) ((1:ℝ)/4-(v₁-v₀)) (1/4) i+
        cellPay (1/2) 0 (v₁-v₀) (1/4) j ≤ (7:ℝ)/8) := by
  constructor
  · intro v₀ v₁ h₀ h₁
    obtain ⟨A,_,B,_⟩:=h₀
    obtain ⟨C,D,_,_⟩:=h₁
    norm_num [cellPay]
    linarith only [A,B,C,D]
  · refine ⟨0,0,by norm_num [couplingValid],by norm_num [couplingValid],?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cellPay]

#print axioms mixed_upper
#print axioms eighth_witness
end
end DecisionStoppingTiming
