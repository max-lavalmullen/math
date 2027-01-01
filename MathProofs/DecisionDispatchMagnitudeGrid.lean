import MathProofs.DecisionDispatchParityReadout
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Exact parity lattice of fact magnitudes, both directions. -/
theorem fact_magnitude_lattice (k:ℝ):
    (∃ x:J→Bool,factMagnitude x=k) ↔
      ∃ j:ℕ,j≤Fintype.card J∧k=|(Fintype.card J:ℝ)-2*(j:ℝ)| := by
  constructor
  · rintro ⟨x,hx⟩
    let S:Finset J:=subsetFacts.symm x
    have E:subsetFacts S=x:=Equiv.apply_symm_apply subsetFacts x
    refine ⟨S.card,card_le_univ _,?_⟩
    rw [←hx,←E,subset_fact_magnitude]
  · rintro ⟨j,hj,rfl⟩
    exact magnitude_of_subset j hj
#print axioms fact_magnitude_lattice
end
end DecisionDispatch
