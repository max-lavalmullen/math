import MathProofs.DecisionStoppingObedienceTiming
namespace DecisionStoppingObedienceCliff
noncomputable section
open Finset
variable {I : Type*} [LinearOrder I]

/-- Finite public information fibers for the two fair bits. -/
def phaseFiber (k j : I) (s : Fin 2 × Fin 2) : Finset (Fin 2 × Fin 2) :=
  if j < k then univ
  else if j = k then univ.filter (fun t : Fin 2 × Fin 2 => t.1=s.1)
  else {s}

theorem phaseFiber_nonempty (k j : I) (s : Fin 2 × Fin 2) :
    s ∈ phaseFiber k j s := by
  unfold phaseFiber
  split_ifs <;> simp

theorem phaseFiber_nested (k i j : I) (h : i ≤ j) (s : Fin 2 × Fin 2) :
    phaseFiber k j s ⊆ phaseFiber k i s := by
  unfold phaseFiber
  by_cases H : i < k
  · simp [H]
  · have J : ¬j < k := fun K => H (lt_of_le_of_lt h K)
    by_cases E : i = k
    · by_cases F : j = k
      · simp [H,J,E,F]
      · simp [H,J,E,F]
    · have F : ¬j = k := fun Z => E (le_antisymm (Z ▸ h) (le_of_not_gt H))
      simp [H,J,E,F]

theorem phaseReceiver_is_conditional_average (k j : I) (s : Fin 2 × Fin 2) (a : Fin 7) :
    phaseReceiver k j s a =
      (∑ t ∈ phaseFiber k j s, recv t a) / ((phaseFiber k j s).card : ℝ) := by
  classical
  obtain ⟨x,y⟩ := s
  unfold phaseReceiver phaseFiber
  by_cases h : j < k
  · simp [h, Fintype.card_prod, before, Fintype.card_fin, Fin.sum_univ_two, Fintype.sum_prod_type]
    <;> ring
  · by_cases e : j = k
    · subst j
      simp only [lt_irrefl,if_false,if_true]
      have X : x = 0 ∨ x = 1 := by omega
      rcases X with X|X
      · subst x
        have E : (univ.filter fun t : Fin 2 × Fin 2 => t.1=(0:Fin 2)) = {(0,0),(0,1)} := by decide
        rw [E]
        simp [middle]
        <;> ring
      · subst x
        have E : (univ.filter fun t : Fin 2 × Fin 2 => t.1=(1:Fin 2)) = {(1,0),(1,1)} := by decide
        rw [E]
        simp [middle]
        <;> ring
    · simp [h,e]

#print axioms phaseFiber_nonempty
#print axioms phaseFiber_nested
#print axioms phaseReceiver_is_conditional_average
end
end DecisionStoppingObedienceCliff
