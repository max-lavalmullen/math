import MathProofs.DecisionCapacityPositiveCyclic
import MathProofs.DecisionCapacityAlphabetBudget
namespace DecisionCapacity
noncomputable section

def cycRelaxed (δ : ℝ) : ℝ := (cycValue δ 9+cycValue δ 12)/2

theorem cyc_expected_budget_lower (δ : ℝ) (D : 0≤δ) :
    AlphabetPass 5 (cycW δ) 4 (cycRelaxed δ) := by
  apply (expected_alphabet_price 5 (cycW δ) 4 (cycRelaxed δ)).2
  refine ⟨by norm_num,fun q hq l L=>?_⟩
  obtain ⟨d3,H3⟩:=(shared_pass_iff_prior (cycW δ) (cycValue δ 9)).1 (cyc_level_three δ D).1 q hq
  obtain ⟨d5,H5⟩:=(shared_pass_iff_prior (cycW δ) (cycValue δ 12)).1 (cyc_level_five δ D).1 q hq
  by_cases h : cycRelaxed δ-l*4≤bookValue (cycW δ) q d3-l*3
  · exact ⟨⟨2,by decide⟩,d3,by norm_num;linarith only [h]⟩
  · refine ⟨⟨4,by decide⟩,d5,?_⟩
    norm_num
    unfold cycRelaxed at *
    linarith only [H3,H5,lt_of_not_ge h]

theorem cyc_hard_vs_expected (δ : ℝ) (D : 0 < δ) :
    AlphabetPass 5 (cycW δ) 4 (cycRelaxed δ) ∧
    ¬SharedPass (Z:=Fin 4) (cycW δ) (cycRelaxed δ) ∧
    cycRelaxed δ-cycValue δ 10=δ/24 := by
  have E : cycRelaxed δ-cycValue δ 10=δ/24:=by unfold cycRelaxed cycValue;push_cast;ring
  refine ⟨cyc_expected_budget_lower δ D.le,?_,E⟩
  intro H
  have K := (cyc_level_four δ D.le).2 _ H
  linarith

theorem near_uninformative_hard_vs_expected (η : ℝ) (H : 0 < η) :
    ∃ δ:ℝ,0 < δ ∧ δ < 1/3 ∧
      (∀ x,0 < cycNoise δ x) ∧ (∑ x,cycNoise δ x=1) ∧ (∀ x,|cycNoise δ x-1/12| < η) ∧
      AlphabetPass 5 (cycW δ) 4 (cycRelaxed δ) ∧
      ¬SharedPass (Z:=Fin 4) (cycW δ) (cycRelaxed δ) := by
  obtain ⟨δ,D,DU,P,S,T,_⟩:=positive_channel_nonconcavity η H
  obtain ⟨A,N,_⟩:=cyc_hard_vs_expected δ D
  exact ⟨δ,D,DU,P,S,T,A,N⟩

#print axioms cyc_expected_budget_lower
#print axioms cyc_hard_vs_expected
#print axioms near_uninformative_hard_vs_expected
end
end DecisionCapacity
