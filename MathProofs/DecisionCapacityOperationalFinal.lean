import MathProofs.DecisionCapacityModeFragility
import MathProofs.DecisionCapacityVariableOperational
import MathProofs.DecisionCapacityRelaxationExact
namespace DecisionCapacity
noncomputable section

theorem cyclic_variable_budget_exact (δ : ℝ) (D : 0≤δ) :
    VariableAlphabetPass 5 (cycW δ) 4 (cycRelaxed δ) ∧
      ∀ R,VariableAlphabetPass 5 (cycW δ) 4 R→R≤cycRelaxed δ := by
  obtain ⟨A,B⟩:=cyc_expected_budget_exact δ D
  exact ⟨(variable_operational_iff 5 (cycW δ) 4 _).2 A,
    fun R h=>B R ((variable_operational_iff 5 (cycW δ) 4 R).1 h)⟩

theorem cyclic_operational_strict_gap (δ : ℝ) (D : 0 < δ) :
    VariableAlphabetPass 5 (cycW δ) 4 (cycRelaxed δ) ∧
      ¬SharedPass (Z:=Fin 4) (cycW δ) (cycRelaxed δ) ∧
      cycRelaxed δ-cycValue δ 10=δ/24 := by
  obtain ⟨A,B,C⟩:=cyc_hard_vs_expected δ D
  exact ⟨(variable_operational_iff 5 (cycW δ) 4 _).2 A,B,C⟩

#print axioms cyclic_variable_budget_exact
#print axioms cyclic_operational_strict_gap
end
end DecisionCapacity
