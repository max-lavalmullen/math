import MathProofs.DecisionStoppingRandomDateOperational
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset Set DecisionStoppingMinimax
/-- The actual date lottery transfers an arbitrary adaptive guarantee R,
with cost exactly Γ, independently of the adversarial coupling. -/
theorem cost_lottery_transfer {X:Type*} [Fintype X] (n:ℕ) {P:Fin (n+1)→Type*}
    [∀ i,Fintype (P i)] (c:ℕ→ℝ) (L:ℝ) (LP:0<L) (C0:c 0=0)
    (CM:∀ i,c i≤c (i+1)) (reward:(i:Fin (n+1))→P i→X→ℝ)
    (K:Set (X→ℝ)) (hK:Convex ℝ K) (ne:K.Nonempty)
    (v:(X→ℝ)→ℕ→ℝ) (R:ℝ)
    (att:∀ x∈K,∀ i:Fin (n+1),∃ p:P i,∑ j,x j*reward i p j=v x i.val)
    (upper:∀ x∈K,R≤∑ i∈range (n+1),compatibilityWeight c L n i*v x i):
    let α:Fin (n+1)→ℝ:=fun i=>compatibilityWeight c L n i.val
    let Γ:=∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i)
    (∀ i,0≤α i) ∧ (∑ i,α i)=1 ∧
    ∃ w:((i:Fin (n+1))→P i)→ℝ,(∀ p,0≤w p) ∧ (∑ p,w p)=1 ∧
      ∀ x∈K,R-Γ≤∑ p,w p*(∑ i,α i*((∑ j,x j*reward i (p i) j)-c i.val)):=by
  dsimp
  let α:Fin (n+1)→ℝ:=fun i=>compatibilityWeight c L n i.val
  have A:∀ i,0≤α i:=fun i=>compatibility_weight_nonneg c L LP CM n i.val
  have T:∑ i,α i=1:=by
    unfold α
    rw [Fin.sum_univ_eq_sum_range]
    exact compatibility_weight_sum c L C0 n
  have H:∀ x∈K,R≤∑ i,α i*v x i.val:=by
    intro x hx
    unfold α
    rw [Fin.sum_univ_eq_sum_range (fun i=>compatibilityWeight c L n i*v x i)]
    exact upper x hx
  obtain ⟨w,wn,wt,wh⟩:=transfer_net α (fun i=>c i.val) reward K hK ne
      (fun x i=>v x i.val) R att H
  have E:(∑ i,α i*c i.val)=∑ i∈range n,max 0 (1-c (i+1)/L)*(c (i+1)-c i):=by
    unfold α
    rw [Fin.sum_univ_eq_sum_range (fun i=>compatibilityWeight c L n i*c i),compatibility_cost c L n C0]
  refine ⟨A,T,w,wn,wt,fun x hx=>?_⟩
  have Q:=wh x hx
  rw [E] at Q
  apply Q.trans_eq
  apply sum_congr rfl
  intro p _
  congr 1
  unfold gross
  rw [show (∑ i,compatibilityWeight c L n i.val*((∑ j,x j*reward i (p i) j)-c i.val))=
    (∑ i,α i*(∑ j,x j*reward i (p i) j))-(∑ i,α i*c i.val) by
      unfold α; simp_rw [mul_sub,sum_sub_distrib],E]
#print axioms cost_lottery_transfer
end
end DecisionStoppingGeneralPayoff
