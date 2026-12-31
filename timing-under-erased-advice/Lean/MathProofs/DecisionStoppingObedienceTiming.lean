import MathProofs.DecisionStoppingObedienceCliff

namespace DecisionStoppingObedienceCliff
noncomputable section
open Finset
variable {I : Type*} [Fintype I] [LinearOrder I]

def phaseReceiver (k j : I) (s : Fin 2 × Fin 2) (a : Fin 7) : ℝ :=
  if j < k then before a else if j = k then middle s.1 a else recv s a

def phaseBest (k j : I) (s : Fin 2 × Fin 2) : Fin 7 :=
  if j < k then 0 else if j = k then middleBest s.1 else afterBest s

theorem phaseBest_unique (k j : I) (s : Fin 2 × Fin 2) (a : Fin 7)
    (h : a ≠ phaseBest k j s) : phaseReceiver k j s a < phaseReceiver k j s (phaseBest k j s) := by
  unfold phaseReceiver phaseBest at *
  by_cases h1 : j < k
  · simp only [h1, if_true] at *
    exact unique_before a h
  · by_cases h2 : j = k
    · subst j
      simp only [lt_irrefl, if_false, if_true] at *
      exact unique_middle s.1 a h
    · simp only [h1, h2, if_false] at *
      exact unique_after s a h

theorem phaseBest_welfare (k j : I) (s : Fin 2 × Fin 2) :
    sender (phaseBest k j s) = if j = k then 1 else 0 := by
  unfold phaseBest
  rcases lt_trichotomy j k with h|h|h
  · simp [h, ne_of_lt h, (sender_cliff s.1 s.2).1]
  · subst j
    simp [(sender_cliff s.1 s.2).2.1]
  · simp [not_lt.mpr h.le, ne_of_gt h, (sender_cliff s.1 s.2).2.2]

/-- A fixed-date obedient policy has welfare exactly 1/N under the
uniform public type and independent fair state bits. -/
theorem phase_fixed_welfare [Nonempty I] (j : I) (Q : I → (Fin 2 × Fin 2) → Fin 7)
    (H : ∀ k s a, phaseReceiver k j s a ≤ phaseReceiver k j s (Q k s)) :
    (∑ k : I, (1/(Fintype.card I:ℝ)) *
        ((∑ s : Fin 2 × Fin 2, sender (Q k s))/4)) = 1/(Fintype.card I:ℝ) := by
  classical
  have E (k : I) (s : Fin 2 × Fin 2) : Q k s = phaseBest k j s := by
    by_contra h
    exact (not_lt_of_ge (H k s (phaseBest k j s))) (phaseBest_unique k j s (Q k s) h)
  simp_rw [E,phaseBest_welfare]
  have T (k : I) : (∑ _s : Fin 2 × Fin 2, if j=k then (1:ℝ) else 0)/4 =
      if j=k then 1 else 0 := by
    by_cases h : j=k <;> simp [h] <;> norm_num
  simp_rw [T]
  simp [mul_ite, eq_comm]

/-- Adaptive public timing chooses its type's middle revelation date. -/
theorem phase_adaptive_welfare [Nonempty I] :
    (∑ k : I, (1/(Fintype.card I:ℝ)) *
        ((∑ s : Fin 2 × Fin 2, sender (phaseBest k k s))/4)) = 1 := by
  simp only [phaseBest_welfare, if_true, sum_const, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have H : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  <;> ring

/-- For nonnegative feasible welfare, the same-date contribution
alone gives a universal factor 1/N even without closure under
refinement. This is tight in the obedient timing experiment. -/
theorem nonnegative_same_date_bound {X : Type*} [Fintype X] [Nonempty I]
    (p : X → ℝ) (PN : ∀ x, 0 ≤ p x) (PT : ∑ x, p x = 1)
    (w v : I → X → ℝ) (WN : ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1)
    (VN : ∀ i x, 0 ≤ v i x) :
    ∑ x, p x * ∑ i, w i x*v i x ≤
      ∑ i, ∑ x, p x * v i x := by
  calc
    _ ≤ ∑ x, p x * ∑ i, v i x := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (PN x)
      apply sum_le_sum
      intro i _
      exact mul_le_of_le_one_left (VN i x) (WN i x).2
    _ = _ := by simp_rw [mul_sum]; rw [sum_comm]

#print axioms phaseBest_unique
#print axioms phaseBest_welfare
#print axioms phase_fixed_welfare
#print axioms phase_adaptive_welfare
#print axioms nonnegative_same_date_bound
end
end DecisionStoppingObedienceCliff
