import MathProofs.DecisionStoppingAdviceOperational
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer DecisionStoppingObedienceCliff
noncomputable section
variable {n m : ℕ} {U : Type*} [Fintype U]

theorem shared_advised_reward_exact (c : ℝ)
    (π : U → ℝ) (PS : ∑ u,π u=1)
    (E : U → Fin (n+1) → Fin (m+1) → ℝ)
    (D : U → Fin (m+1) → Fin (n+1) → ℝ)
    (Q : U → Fin (n+1) → Fin (m+1) → Fin (n+1) → (Fin 2 × Fin 2) → Fin 7 → ℝ)
    (ES : ∀ u k,∑ z,E u k z=1) (DS : ∀ u z,∑ j,D u z j=1)
    (QN : ∀ u k z j t v,0 ≤ Q u k z j t v)
    (QS : ∀ u k z j t,∑ v,Q u k z j t v=1)
    (O : ∀ u k z j t v,0 < Q u k z j t v → ∀ v',phaseReceiver k j t v' ≤ phaseReceiver k j t v)
    (k : Fin (n+1)) :
    (∑ u,π u*advisedReward c c (E u) (D u) (Q u) k) = 1-sharedRisk c π E D k := by
  unfold sharedRisk
  simp_rw [advised_reward_exact c c _ _ _ (ES _) (DS _) (QN _) (QS _) (O _),
    mul_sub,mul_one,sum_sub_distrib,PS]

theorem shared_advice_operational_lower (c : ℝ) (C : 0 ≤ c)
    (π : U → ℝ) (PN : ∀ u,0 ≤ π u) (PS : ∑ u,π u=1)
    (E : U → Fin (n+1) → Fin (m+1) → ℝ)
    (D : U → Fin (m+1) → Fin (n+1) → ℝ)
    (Q : U → Fin (n+1) → Fin (m+1) → Fin (n+1) → (Fin 2 × Fin 2) → Fin 7 → ℝ)
    (EN : ∀ u k z,0 ≤ E u k z) (ES : ∀ u k,∑ z,E u k z=1)
    (DN : ∀ u z j,0 ≤ D u z j) (DS : ∀ u z,∑ j,D u z j=1)
    (QN : ∀ u k z j t v,0 ≤ Q u k z j t v)
    (QS : ∀ u k z j t,∑ v,Q u k z j t v=1)
    (O : ∀ u k z j t v,0 < Q u k z j t v → ∀ v',phaseReceiver k j t v' ≤ phaseReceiver k j t v) :
    ∃ k, (∑ u,π u*advisedReward c c (E u) (D u) (Q u) k) ≤ 1-c*(1-(m+1:ℝ)/(n+1)) := by
  obtain ⟨k,H⟩ := shared_symmetric_lower c C π E D PN PS EN ES DN DS
  refine ⟨k,?_⟩
  rw [shared_advised_reward_exact c π PS E D Q ES DS QN QS O]
  exact sub_le_sub_left H 1

theorem shared_advice_operational_upper (c : ℝ) (H : m ≤ n) :
    ∃ (π : Equiv.Perm (Fin (n+1)) → ℝ)
      (E : Equiv.Perm (Fin (n+1)) → Fin (n+1) → Fin (m+1) → ℝ)
      (D : Equiv.Perm (Fin (n+1)) → Fin (m+1) → Fin (n+1) → ℝ),
      (∀ u, 0 ≤ π u) ∧ (∑ u, π u=1) ∧
      (∀ u k z, 0 ≤ E u k z) ∧ (∀ u k, ∑ z, E u k z = 1) ∧
      (∀ u z j, 0 ≤ D u z j) ∧ (∀ u z, ∑ j, D u z j = 1) ∧
      ∀ k, (∑ u,π u*advisedReward c c (E u) (D u) advisedBest k) = 1-c*(1-(m+1:ℝ)/(n+1)) := by
  obtain ⟨π,E,D,PN,PS,EN,ES,DN,DS,S⟩ := shared_symmetric_upper c H
  obtain ⟨QN,QS,O⟩ := advisedBest_valid (n:=n) (m:=m)
  refine ⟨π,E,D,PN,PS,EN,ES,DN,DS,fun k=>?_⟩
  rw [shared_advised_reward_exact c π PS E D (fun _=>advisedBest) ES DS
    (fun _=>QN) (fun _=>QS) (fun _=>O),S]

theorem three_date_two_message_gap :
    privateBound 1 1 1 = (1/2:ℝ) ∧ (1:ℝ)*(1-(1+1:ℝ)/(2+1)) = 1/3 := by
  norm_num [privateBound,geoSum,Finset.sum_range_succ]

#print axioms shared_advised_reward_exact
#print axioms shared_advice_operational_lower
#print axioms shared_advice_operational_upper
#print axioms three_date_two_message_gap
end
end DecisionStoppingAdvice
