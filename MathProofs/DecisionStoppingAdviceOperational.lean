import MathProofs.DecisionStoppingAdviceUpper
import MathProofs.DecisionStoppingAdviceShared
import MathProofs.DecisionStoppingObedienceVariation
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer DecisionStoppingObedienceCliff
noncomputable section
variable {n m s : ℕ}

/-- Type k and two fair bits are drawn independently. The encoder sees k,
not either bit. Conditional on k, observing the message, seed or committed
date does not change the bit distribution. Type k is disclosed AFTER
commitment and BEFORE date zero; then the public phase fibers apply. -/
def advisedReward (a b : ℝ)
    (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ)
    (Q : Fin (n+1) → Fin (m+1) → Fin (n+1) → (Fin 2 × Fin 2) → Fin 7 → ℝ)
    (k : Fin (n+1)) : ℝ :=
  ∑ z, E k z * ∑ j, D z j *
    ((∑ t : Fin 2 × Fin 2, ∑ u, Q k z j t u * senderParam a b u)/4)

/-- Full obedience produces unique phase response; private-code risk is
exactly the typewise welfare loss, no artificial restriction on receiver
mixtures at a reached public history. -/
theorem advised_reward_exact (a b : ℝ)
    (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ)
    (Q : Fin (n+1) → Fin (m+1) → Fin (n+1) → (Fin 2 × Fin 2) → Fin 7 → ℝ)
    (ES : ∀ k, ∑ z, E k z=1) (DS : ∀ z, ∑ j, D z j=1)
    (QN : ∀ k z j t u, 0 ≤ Q k z j t u)
    (QS : ∀ k z j t, ∑ u, Q k z j t u=1)
    (O : ∀ k z j t u, 0 < Q k z j t u → ∀ u', phaseReceiver k j t u' ≤ phaseReceiver k j t u)
    (k : Fin (n+1)) :
    advisedReward a b E D Q k = 1-privateRisk a b E D k := by
  have R (z : Fin (m+1)) (j : Fin (n+1)) :
      ((∑ t : Fin 2 × Fin 2, ∑ u, Q k z j t u * senderParam a b u)/4) = peakProfile a b j k := by
    have V (t : Fin 2 × Fin 2) :=
      obedient_mixture_exact a b k j t (Q k z j t) (QN k z j t) (QS k z j t) (O k z j t)
    simp_rw [V]
    simp [Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] <;> ring
  have T (z : Fin (m+1)) : ∑ j, D z j * peakProfile a b j k = 1-dateRisk a b (D z) k := by
    simp only [peakProfile,dateRisk,mul_sub,mul_one,sum_sub_distrib,DS]
  unfold advisedReward privateRisk
  simp_rw [R,T,mul_sub,mul_one,sum_sub_distrib,ES]

/-- Explicit obedient policy exists at every date and public phase. -/
def advisedBest (k : Fin (n+1)) (_z : Fin (m+1)) (j : Fin (n+1)) (t : Fin 2 × Fin 2) (u : Fin 7) : ℝ :=
  if u = phaseBest k j t then 1 else 0

theorem advisedBest_valid :
    (∀ (k : Fin (n+1)) (z : Fin (m+1)) j t u, 0 ≤ advisedBest k z j t u) ∧
    (∀ (k : Fin (n+1)) (z : Fin (m+1)) j t, ∑ u, advisedBest k z j t u=1) ∧
    (∀ (k : Fin (n+1)) (z : Fin (m+1)) j t u, 0 < advisedBest k z j t u →
      ∀ u', phaseReceiver k j t u' ≤ phaseReceiver k j t u) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro k z j t u; unfold advisedBest; split <;> norm_num
  · intro k z j t; simp [advisedBest]
  · intro k z j t u h u'
    have e : u=phaseBest k j t := by by_contra h';simp [advisedBest,h'] at h
    subst u
    exact phaseBest_is_best k j t u'

theorem advisedBest_observable (k : Fin (n+1)) (z : Fin (m+1)) (j : Fin (n+1))
    (t t' : Fin 2 × Fin 2) (H : t' ∈ phaseFiber k j t) (u : Fin 7) :
    advisedBest k z j t u=advisedBest k z j t' u := by
  simp [advisedBest,phaseBest_observable k j t t' H]

theorem adaptive_type_exact (a b : ℝ) (k : Fin (n+1)) (t : Fin 2 × Fin 2) :
    senderParam a b (phaseBest k k t) = 1 := by
  rw [phaseParam_welfare]
  simp [peakProfile,feeGame]

theorem advice_private_operational (a b : ℝ) (A : 0 ≤ a) (B : 0 < b)
    (HL : (m+1)*s < n+1) (HU : n+1 ≤ (m+1)*(s+1)) :
    (∃ (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ),
      (∀ k z, 0 ≤ E k z) ∧ (∀ k, ∑ z,E k z=1) ∧
      (∀ z j, 0 ≤ D z j) ∧ (∀ z, ∑ j,D z j=1) ∧
      ∀ k, 1-privateBound a b s ≤ advisedReward a b E D advisedBest k) ∧
    (∀ (E : Fin (n+1) → Fin (m+1) → ℝ) (D : Fin (m+1) → Fin (n+1) → ℝ)
      (Q : Fin (n+1) → Fin (m+1) → Fin (n+1) → (Fin 2 × Fin 2) → Fin 7 → ℝ),
      (∀ k z, 0 ≤ E k z) → (∀ k, ∑ z,E k z=1) →
      (∀ z j, 0 ≤ D z j) → (∀ z, ∑ j,D z j=1) →
      (∀ k z j t u, 0 ≤ Q k z j t u) →
      (∀ k z j t, ∑ u,Q k z j t u=1) →
      (∀ k z j t u, 0 < Q k z j t u → ∀ u',phaseReceiver k j t u'≤phaseReceiver k j t u) →
      ∃ k, advisedReward a b E D Q k ≤ 1-privateBound a b s) := by
  obtain ⟨E,D,EN,ES,DN,DS,H⟩ := private_upper a b A B HU
  obtain ⟨QN,QS,O⟩ := advisedBest_valid (n:=n) (m:=m)
  constructor
  · refine ⟨E,D,EN,ES,DN,DS,fun k=>?_⟩
    rw [advised_reward_exact a b E D advisedBest ES DS QN QS O]
    exact sub_le_sub_left (H k) 1
  · intro E D Q EN ES DN DS QN QS O
    obtain ⟨k,hk⟩ := private_lower a b A B E D EN ES DN DS HL
    refine ⟨k,?_⟩
    rw [advised_reward_exact a b E D Q ES DS QN QS O]
    exact sub_le_sub_left hk 1

#print axioms advised_reward_exact
#print axioms advisedBest_observable
#print axioms adaptive_type_exact
#print axioms advice_private_operational
end
end DecisionStoppingAdvice
