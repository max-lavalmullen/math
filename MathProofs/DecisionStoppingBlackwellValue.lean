import MathProofs.DecisionStoppingBlackwellCoherent
namespace DecisionStoppingBlackwell
noncomputable section
open Finset
universe u
variable {S A B C:Type u} [Fintype S] [Fintype A] [Fintype B] [Fintype C]

def payoff (p:S→ℝ) (U:S→C→ℝ) (Q:S→C→ℝ):ℝ:=∑ s,∑ c,p s*Q s c*U s c

theorem garbling_policy {P:S→A→ℝ} {Q:S→B→ℝ}
    (D:Dominates P Q) (K:B→C→ℝ) (HK:Stochastic K):
    ∃ K':A→C→ℝ,Stochastic K' ∧ compose P K'=compose Q K:=by
  obtain ⟨L,HL,E⟩:=D
  exact ⟨compose L K,stochastic_compose L K HL HK,by rw [←compose_assoc,E]⟩

theorem garbling_payoff {P:S→A→ℝ} {Q:S→B→ℝ}
    (D:Dominates P Q) (K:B→C→ℝ) (HK:Stochastic K) (p:S→ℝ) (U:S→C→ℝ):
    ∃ K':A→C→ℝ,Stochastic K' ∧ payoff p U (compose P K')=payoff p U (compose Q K):=by
  obtain ⟨K',H,E⟩:=garbling_policy D K HK
  exact ⟨K',H,by rw [E]⟩

/-- The full attainable distribution of state and action agrees for
Blackwell-equivalent experiments, for every action menu. -/
theorem equivalent_action_sets {P:S→A→ℝ} {Q:S→B→ℝ}
    (D:Dominates P Q) (E:Dominates Q P) (v:S→C→ℝ):
    (∃ K:A→C→ℝ,Stochastic K ∧ compose P K=v) ↔
    (∃ K:B→C→ℝ,Stochastic K ∧ compose Q K=v):=by
  constructor
  · rintro ⟨K,H,J⟩
    obtain ⟨K',H',J'⟩:=garbling_policy E K H
    exact ⟨K',H',J'.trans J⟩
  · rintro ⟨K,H,J⟩
    obtain ⟨K',H',J'⟩:=garbling_policy D K H
    exact ⟨K',H',J'.trans J⟩

#print axioms garbling_payoff
#print axioms equivalent_action_sets
end
end DecisionStoppingBlackwell
