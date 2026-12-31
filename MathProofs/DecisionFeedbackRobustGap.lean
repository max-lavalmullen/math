import MathProofs.DecisionFeedbackUnified
namespace DecisionFeedback
open Finset
noncomputable section
variable {X M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype M] [DecidableEq M] [Nonempty M]

theorem triple_subset_bad (p:Protocol X (Fin 2) M) (S:Finset X)
    (M2:2≤Fintype.card M) (C:2*(Fintype.card M-1)<S.card) :
    ∃ H∈S.powersetCard 3,(successes p H).card<3 := by
  classical
  by_contra N
  have N' : ∀ H∈S.powersetCard 3,3≤(successes p H).card := by
    intro H HH
    exact le_of_not_gt (fun h=>N ⟨H,HH,h⟩)
  let f : {x // x∈S}→M:=fun x=>p.encoder 0 x.val
  let g : {x // x∈S}→M:=fun x=>p.encoder 1 x.val
  have T : tripleSeparated f g := by
    intro a b c A B C'
    have A' : a.val≠b.val := fun h=>A (Subtype.ext h)
    have B' : a.val≠c.val := fun h=>B (Subtype.ext h)
    have C'' : b.val≠c.val := fun h=>C' (Subtype.ext h)
    let H : Finset X:={a.val,b.val,c.val}
    have hc:H.card=3:=card_eq_three.mpr ⟨_,_,_,A',B',C'',rfl⟩
    have HS:H⊆S:=by
      intro x hx
      simp only [H,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact a.prop
      · exact b.prop
      · exact c.prop
    have HE:successes p H=H := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      change H.card≤(successes p H).card
      rw [hc]
      exact N' H (mem_powersetCard.mpr ⟨HS,hc⟩)
    have inj:=protocol_perfect_hash p H HE
    generalize hb:p.feedback H=d at inj
    fin_cases d
    · left
      exact ⟨fun h=>A' (inj (by simp [H]) (by simp [H]) h),
        fun h=>B' (inj (by simp [H]) (by simp [H]) h),
        fun h=>C'' (inj (by simp [H]) (by simp [H]) h)⟩
    · right
      exact ⟨fun h=>A' (inj (by simp [H]) (by simp [H]) h),
        fun h=>B' (inj (by simp [H]) (by simp [H]) h),
        fun h=>C'' (inj (by simp [H]) (by simp [H]) h)⟩
  have U:=triple_capacity_upper f g (by rw [Fintype.card_coe];omega) M2 T
  rw [Fintype.card_coe] at U
  omega

theorem triple_pure_subset_gap (p:Protocol X (Fin 2) M) (S:Finset X)
    (M2:2≤Fintype.card M) (C:2*(Fintype.card M-1)<S.card) :
    (∑ H∈S.powersetCard 3,(successes p H).card)+1 ≤ 3*S.card.choose 3 := by
  obtain ⟨H,HH,bad⟩:=triple_subset_bad p S M2 C
  have E: (∑ K∈S.powersetCard 3,(successes p K).card)+1 ≤ ∑ K∈S.powersetCard 3,(3:ℕ) := by
    rw [←sum_erase_add _ _ HH,←sum_erase_add _ _ HH]
    have A : (∑ K∈(S.powersetCard 3).erase H,(successes p K).card)≤∑ K∈(S.powersetCard 3).erase H,(3:ℕ) := by
      apply sum_le_sum;intro K hK
      have KK:K.card=3:=(mem_powersetCard.mp (mem_erase.mp hK).2).2
      have z:=card_le_card (filter_subset (fun x=>decoded p K x=x) K)
      change (successes p K).card≤K.card at z
      omega
    omega
  rw [sum_const,card_powersetCard,nsmul_eq_mul] at E
  simpa [Nat.mul_comm] using E

theorem triple_stochastic_subset_gap (p:StochasticProtocol X (Fin 2) M) (S:Finset X)
    (M2:2≤Fintype.card M) (C:2*(Fintype.card M-1)<S.card) :
    (∑ H∈S.powersetCard 3,∑ x∈H,stochPay p H x)≤3*(S.card.choose 3:ℝ)-1 := by
  simp_rw [pure_mixture_exact p]
  -- commute the two incidence sums with the pure-table mixture
  have E : (∑ H∈S.powersetCard 3,∑ x∈H,∑ t:Tables X (Fin 2) M,
      protocolWeight p t*payoff (tableProtocol t) H x) =
      ∑ t:Tables X (Fin 2) M,protocolWeight p t*(∑ H∈S.powersetCard 3,∑ x∈H,payoff (tableProtocol t) H x) := by
    calc
      _ = ∑ H∈S.powersetCard 3,∑ t:Tables X (Fin 2) M,∑ x∈H,protocolWeight p t*payoff (tableProtocol t) H x := by
        apply sum_congr rfl;intro H _;rw [sum_comm]
      _ = ∑ t:Tables X (Fin 2) M,∑ H∈S.powersetCard 3,∑ x∈H,protocolWeight p t*payoff (tableProtocol t) H x := by rw [sum_comm]
      _ = _ := by simp_rw [←mul_sum]
  rw [E]
  simp_rw [payoff_sum]
  calc
    _ ≤ ∑ t:Tables X (Fin 2) M,protocolWeight p t*(3*(S.card.choose 3:ℝ)-1) := by
      apply sum_le_sum;intro t _
      apply mul_le_mul_of_nonneg_left _ (protocol_weight_nonneg p t)
      have A : (∑ H∈S.powersetCard 3,((successes (tableProtocol t) H).card:ℝ))+1≤3*(S.card.choose 3:ℝ) := by exact_mod_cast triple_pure_subset_gap (tableProtocol t) S M2 C
      linarith
    _ = _ := by rw [←sum_mul,protocol_weight_sum,one_mul]

theorem triple_shared_robust_gap {Z:Type} [Fintype Z] (p:Z→StochasticProtocol X (Fin 2) M) (w:Z→ℝ)
    (WN:∀ z,0≤w z) (WS:∑ z,w z=1)
    (M2:2≤Fintype.card M) (N:2*Fintype.card M-1≤Fintype.card X) (R:ℝ)
    (H:∀ i:Incidence X 3,R≤∑ z,w z*stochPay (p z) i.val.1 i.val.2) :
    R ≤ 1-1/(3*(((2*Fintype.card M-1:ℕ).choose 3):ℝ)) := by
  classical
  let m:=2*Fintype.card M-1
  obtain ⟨S,_,CS⟩:=exists_subset_card_eq (s:=(univ:Finset X)) (n:=m) (by rw [card_univ];exact N)
  have C:2*(Fintype.card M-1)<S.card:=by rw [CS];dsimp [m];omega
  have SP:3≤S.card:=by omega
  have P:0<3*(S.card.choose 3:ℝ):=mul_pos (by norm_num) (by exact_mod_cast Nat.choose_pos SP)
  have lower : 3*(S.card.choose 3:ℝ)*R≤∑ K∈S.powersetCard 3,∑ x∈K,∑ z,w z*stochPay (p z) K x := by
    calc
      _ = ∑ K∈S.powersetCard 3,∑ x∈K,R := by
        have E (K:Finset X) (hK:K∈S.powersetCard 3) : (∑ x∈K,R)=3*R := by
          rw [sum_const,(mem_powersetCard.mp hK).2,nsmul_eq_mul]
          norm_num
        rw [sum_congr rfl E,sum_const,card_powersetCard,nsmul_eq_mul]
        ring
      _ ≤ _ := sum_le_sum fun K hK=>sum_le_sum fun x hx=>H ⟨(K,x),(mem_powersetCard.mp hK).2,hx⟩
  have upper : (∑ K∈S.powersetCard 3,∑ x∈K,∑ z,w z*stochPay (p z) K x)≤3*(S.card.choose 3:ℝ)-1 := by
    have E : (∑ K∈S.powersetCard 3,∑ x∈K,∑ z,w z*stochPay (p z) K x)=
        ∑ z,w z*(∑ K∈S.powersetCard 3,∑ x∈K,stochPay (p z) K x) := by
      calc
        _ = ∑ K∈S.powersetCard 3,∑ z,∑ x∈K,w z*stochPay (p z) K x := by
          apply sum_congr rfl;intro K _;rw [sum_comm]
        _ = ∑ z,∑ K∈S.powersetCard 3,∑ x∈K,w z*stochPay (p z) K x := by rw [sum_comm]
        _ = _ := by simp_rw [←mul_sum]
    rw [E]
    calc
      _ ≤ ∑ z,w z*(3*(S.card.choose 3:ℝ)-1) := sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (triple_stochastic_subset_gap (p z) S M2 C) (WN z)
      _ = _ := by rw [←sum_mul,WS,one_mul]
  have R' : R≤1-1/(3*(S.card.choose 3:ℝ)) := by
    have A : R≤(3*(S.card.choose 3:ℝ)-1)/(3*(S.card.choose 3:ℝ)) := by
      apply (le_div_iff₀ P).2
      simpa [mul_comm] using lower.trans upper
    rw [sub_div,div_self P.ne'] at A
    exact A
  rwa [CS] at R'

#print axioms triple_subset_bad
#print axioms triple_stochastic_subset_gap
#print axioms triple_shared_robust_gap
end
end DecisionFeedback
