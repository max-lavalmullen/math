import MathProofs.CorrelationGapBlockNearestOptimal
namespace MathProofs.CorrelationGapBlockGridReduction
def largeL (r:Fin 21)(n:ℕ):ℕ:=(if r.val<9 then 84+r.val else if r.val=20 then 146 else 63+r.val)+21*n
theorem all_sizes_covered (L:ℕ)(hL:0<L):
    L=1 ∨ L=12 ∨ ((2≤L ∧ L≤71 ∧ L≠12) ∨ L=83 ∨ L=104 ∨ L=125) ∨
    ∃r:Fin 21,∃n:ℕ,L=largeL r n:=by
  by_cases H:L≤71
  · rcases eq_or_ne L 1 with rfl|O
    · exact Or.inl rfl
    rcases eq_or_ne L 12 with rfl|T
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr (Or.inl (Or.inl ⟨by omega,H,T⟩)))
  by_cases S:L=83∨L=104∨L=125
  · exact Or.inr (Or.inr (Or.inl (Or.inr S)))
  refine Or.inr (Or.inr (Or.inr ?_))
  let r:Fin 21:=⟨L%21,Nat.mod_lt _ (by decide)⟩
  have E:r.val=L%21:=rfl
  have D:L=21*(L/21)+L%21:=by omega
  by_cases R:r.val<9
  · refine ⟨r,L/21-4,?_⟩
    unfold largeL
    rw [if_pos R]
    omega
  by_cases R':r.val=20
  · refine ⟨r,L/21-6,?_⟩
    unfold largeL
    rw [if_neg R,if_pos R']
    omega
  · refine ⟨r,L/21-3,?_⟩
    unfold largeL
    rw [if_neg R,if_neg R']
    omega

#print axioms all_sizes_covered
end MathProofs.CorrelationGapBlockGridReduction
