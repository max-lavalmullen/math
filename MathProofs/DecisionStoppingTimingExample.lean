import MathProofs.DecisionStoppingTimingActual
namespace DecisionStoppingTiming
noncomputable section
/-- Positive-probability binary experiments, with nontrivial ambiguity.
Waiting costs 1/4. Best of either precommitted marginal = 7/10, yet
a pure history-dependent policy guarantees 59/80. -/
theorem timing_separation :
    (∀ v₀ v₁:ℝ,couplingValid (1/2) (1/40) (1/40) v₀ →
      couplingValid (1/2) (9/40) (19/40) v₁ →
      (59:ℝ)/80 ≤ cellPay (19/40) (11/40) ((18:ℝ)/40-(v₁-v₀)) (1/4) 4+
         cellPay (1/40) (9/40) (v₁-v₀) (1/4) 1) ∧
    (∃ v₀ v₁:ℝ,couplingValid (1/2) (1/40) (1/40) v₀ ∧
      couplingValid (1/2) (9/40) (19/40) v₁ ∧
      ∀ i j:Fin 6,cellPay (19/40) (11/40) ((18:ℝ)/40-(v₁-v₀)) (1/4) i+
        cellPay (1/40) (9/40) (v₁-v₀) (1/4) j ≤ (59:ℝ)/80) ∧
    max (max (19/40:ℝ) (11/40)+max (1/40) (9/40))
      (max (19/40) (1/40)+max (1/40) (19/40)-1/4)=7/10 := by
  refine ⟨?_,?_,?_⟩
  · intro v₀ v₁ h₀ h₁
    obtain ⟨_,A,_,_⟩:=h₁
    obtain ⟨B,_,_,_⟩:=h₀
    norm_num [cellPay]
    linarith only [A,B]
  · refine ⟨0,9/40,by norm_num [couplingValid],by norm_num [couplingValid],?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [cellPay]
  · norm_num [max_def]

#print axioms timing_separation
end
end DecisionStoppingTiming
