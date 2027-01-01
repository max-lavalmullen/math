import Mathlib.Tactic
namespace DecisionInvariant
open Finset
noncomputable section
variable {S J:Type} [Fintype S] [DecidableEq S]

def orbitAverage (G:Subgroup (Equiv.Perm S)) [Fintype G] (f:S→ℝ) (s:S):ℝ :=
  (∑ σ:G,f ((σ:Equiv.Perm S) s))/(Fintype.card G:ℝ)

theorem orbit_average_constant (G:Subgroup (Equiv.Perm S)) [Fintype G]
    (f:S→ℝ) (s t:S) (τ:G) (h:(τ:Equiv.Perm S) s=t):
    orbitAverage G f s=orbitAverage G f t := by
  unfold orbitAverage
  congr 1
  rw [←Equiv.sum_comp (Equiv.mulRight τ) (fun σ:G=>f ((σ:Equiv.Perm S) s))]
  apply sum_congr rfl;intro σ _
  change f ((σ:Equiv.Perm S) ((τ:Equiv.Perm S) s))=_
  rw [h]

/-- Relative to any fiber-preserving, fiber-transitive group, averaging a feasible
policy over the group makes the payoff a function only of the observable fiber. -/
theorem fiber_average_constant (G:Subgroup (Equiv.Perm S)) [Fintype G]
    (F:S→J) (trans:∀ s t,F s=F t→∃ τ:G,(τ:Equiv.Perm S) s=t)
    (f:S→ℝ) (s t:S) (h:F s=F t):
    orbitAverage G f s=orbitAverage G f t := by
  obtain ⟨τ,hτ⟩:=trans s t h
  exact orbit_average_constant G f s t τ hτ

/-- The orbit-averaged payoff is constant on each fiber; hence arbitrary changes
of conditional prior inside fibers that preserve fiber masses cannot change its value. -/
theorem conditional_prior_invariance (G:Subgroup (Equiv.Perm S)) [Fintype G]
    [Fintype J] [DecidableEq J]
    (F:S→J) (trans:∀ s t,F s=F t→∃ τ:G,(τ:Equiv.Perm S) s=t)
    (f:S→ℝ) (q r:S→ℝ)
    (same:∀ j,(∑ s:S,if F s=j then q s else 0)=(∑ s:S,if F s=j then r s else 0)):
    (∑ s:S,q s*orbitAverage G f s)=∑ s:S,r s*orbitAverage G f s := by
  classical
  let u:J→ℝ:=fun j=>if h:∃ s,F s=j then orbitAverage G f (Classical.choose h) else 0
  have eq (s:S):orbitAverage G f s=u (F s):=by
    unfold u
    rw [dif_pos (show ∃ t,F t=F s from ⟨s,rfl⟩)]
    exact fiber_average_constant G F trans f s _ (Classical.choose_spec (show ∃ t,F t=F s from ⟨s,rfl⟩)).symm
  simp_rw [eq]
  have fold (p:S→ℝ):
    (∑ s,p s*u (F s))=∑ j:J,(∑ s:S,if F s=j then p s else 0)*u j := by
    calc
      _ =∑ s:S,∑ j:J,(if F s=j then p s else 0)*u j:=by
        apply sum_congr rfl;intro s _
        rw [sum_eq_single (F s)]
        · simp
        · intro j _ hj;simp [Ne.symm hj]
        · simp
      _ =∑ j:J,∑ s:S,(if F s=j then p s else 0)*u j:=sum_comm
      _ =_:=by simp_rw [←sum_mul]
  rw [fold q,fold r]
  apply sum_congr rfl;intro j _
  rw [same j]

#print axioms orbit_average_constant
#print axioms conditional_prior_invariance
end
end DecisionInvariant
