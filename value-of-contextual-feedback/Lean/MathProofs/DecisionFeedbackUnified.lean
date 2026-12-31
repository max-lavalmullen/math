import MathProofs.DecisionFeedbackOperational
import MathProofs.DecisionFeedbackGeneral
import MathProofs.DecisionFeedbackTriple
namespace DecisionFeedback
open Finset
noncomputable section
variable {X B M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]

theorem general_stochastic_upper (p:StochasticProtocol X B M) (k:ℕ) :
    stochasticUniformScore (k:=k) p≤generalValue (X:=X) (B:=B) (M:=M) k := by
  rw [stochastic_uniform_mixture]
  calc
    _ ≤ ∑ t:Tables X B M,protocolWeight p t*generalValue (X:=X) (B:=B) (M:=M) k :=
      sum_le_sum fun t _=>mul_le_mul_of_nonneg_left (complete_family_upper (tableProtocol t) k) (protocol_weight_nonneg p t)
    _ = _ := by rw [←sum_mul,protocol_weight_sum,one_mul]

theorem general_shared_upper {S:Type} [Fintype S] (p:S→StochasticProtocol X B M) (w:S→ℝ)
    (WN:∀ s,0≤w s) (WS:∑ s,w s=1) (k:ℕ) (K0:0<k) (K:k≤Fintype.card X)
    (R:ℝ) (H:∀ i:Incidence X k,R≤∑ s,w s*stochPay (p s) i.val.1 i.val.2) :
    R≤generalValue (X:=X) (B:=B) (M:=M) k := by
  have nc : 0<Fintype.card (Incidence X k) := by
    rw [incidence_card];exact Nat.mul_pos (Nat.choose_pos K) K0
  have pos : 0<(Fintype.card (Incidence X k):ℝ):=by exact_mod_cast nc
  have A : R≤(∑ i:Incidence X k,∑ s,w s*stochPay (p s) i.val.1 i.val.2)/
    (Fintype.card (Incidence X k):ℝ) := by
    apply (le_div_iff₀ pos).2
    calc
      _ = ∑ i:Incidence X k,R := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i _=>H i
  have E : (∑ i:Incidence X k,∑ s,w s*stochPay (p s) i.val.1 i.val.2)/
    (Fintype.card (Incidence X k):ℝ)=∑ s,w s*stochasticUniformScore (k:=k) (p s) := by
    rw [sum_comm,sum_div]
    simp_rw [←mul_sum,mul_div_assoc]
    rfl
  rw [E] at A
  apply A.trans
  calc
    _ ≤ ∑ s,w s*generalValue (X:=X) (B:=B) (M:=M) k :=
      sum_le_sum fun s _=>mul_le_mul_of_nonneg_left (general_stochastic_upper (p s) k) (WN s)
    _ = _ := by rw [←sum_mul,WS,one_mul]

theorem general_stochastic_attained (k:ℕ) :
    ∃ p:Equiv.Perm X→StochasticProtocol X B M,∀ i:Incidence X k,
      (∑ σ,stochPay (p σ) i.val.1 i.val.2)/(Fintype.card (Equiv.Perm X):ℝ)=
        generalValue (X:=X) (B:=B) (M:=M) k := by
  obtain ⟨p,H⟩:=complete_family_randomized_optimum (X:=X) (B:=B) (M:=M) k
  refine ⟨fun σ=>pureStochastic (transported p σ),fun i=>?_⟩
  simp_rw [pureStochastic_pay]
  exact H i

theorem general_value_closed (h:ℕ) (K:h+1≤Fintype.card X) (CAP:h+1≤2 ∨ Fintype.card M≤2) :
    generalValue (X:=X) (B:=B) (M:=M) (h+1)=exactValue (Fintype.card X) (Fintype.card (B→M)) h := by
  apply le_antisymm
  · exact uniform_upper (greedy (bestEncoder (h+1))) h K CAP
  · obtain ⟨p,H⟩:=uniform_attained (X:=X) (B:=B) (M:=M) h K CAP
    rw [←H]
    exact complete_family_upper p (h+1)

theorem incpay_le_one {k:ℕ} (p:Protocol X B M) (i:Incidence X k) :
    incPay p i≤1 := by unfold incPay payoff;split_ifs <;> norm_num

theorem uniform_le_one (k:ℕ) (p:Protocol X B M) (K0:0<k) (K:k≤Fintype.card X) :
    uniformScore (k:=k) p≤1 := by
  have nc : 0<Fintype.card (Incidence X k) := by
    rw [incidence_card];exact Nat.mul_pos (Nat.choose_pos K) K0
  have pos : 0<(Fintype.card (Incidence X k):ℝ):=by exact_mod_cast nc
  unfold uniformScore
  apply (div_le_iff₀ pos).2
  calc
    _ ≤ ∑ i:Incidence X k,(1:ℝ) := sum_le_sum fun i _=>incpay_le_one p i
    _ = _ := by simp

theorem uniform_one_correct (k:ℕ) (p:Protocol X B M) (K0:0<k) (K:k≤Fintype.card X)
    (H:uniformScore (k:=k) p=1) : ∀ i:Incidence X k,decoded p i.val.1 i.val.2=i.val.2 := by
  have nc : 0<Fintype.card (Incidence X k) := by
    rw [incidence_card];exact Nat.mul_pos (Nat.choose_pos K) K0
  have pos : 0<(Fintype.card (Incidence X k):ℝ):=by exact_mod_cast nc
  unfold uniformScore at H
  have E: (∑ i:Incidence X k,incPay p i)=(Fintype.card (Incidence X k):ℝ) := by
    simpa using (div_eq_iff pos.ne').mp H
  intro i
  by_contra hi
  have Z:incPay p i=0:=by simp [incPay,payoff,hi]
  have Hlt : (∑ j:Incidence X k,incPay p j)<∑ j:Incidence X k,(1:ℝ) :=
    sum_lt_sum (fun j _=>incpay_le_one p j) ⟨i,mem_univ _,by rw [Z];norm_num⟩
  rw [E] at Hlt
  simp at Hlt

theorem value_one_iff_perfect_family (k:ℕ) (K0:0<k) (K:k≤Fintype.card X) :
    generalValue (X:=X) (B:=B) (M:=M) k=1 ↔
      ∃ e:B→X→M,∀ H:Finset X,H.card=k→∃ b:B,Set.InjOn (e b) ↑H := by
  constructor
  · intro H
    let p:Protocol X B M:=greedy (bestEncoder k)
    have C:=uniform_one_correct k p K0 K H
    refine ⟨p.encoder,fun H HH=>⟨p.feedback H,?_⟩⟩
    apply protocol_perfect_hash p H
    apply (full_correct_iff p H).1
    intro x hx
    exact C ⟨(H,x),HH,hx⟩
  · rintro ⟨e,he⟩
    let p:=greedy e
    have C (i:Incidence X k) : incPay p i=1 := by
      have P:=perfect_hash_greedy e i.val.1
      have HH:=P.2 (he i.val.1 i.prop.1)
      have CX:decoded p i.val.1 i.val.2=i.val.2:=(full_correct_iff p i.val.1).2 HH i.val.2 i.prop.2
      simp [incPay,payoff,CX]
    have nc : 0<Fintype.card (Incidence X k) := by
      rw [incidence_card];exact Nat.mul_pos (Nat.choose_pos K) K0
    have pos:0<(Fintype.card (Incidence X k):ℝ):=by exact_mod_cast nc
    have A:uniformScore (k:=k) p=1:=by
      unfold uniformScore
      simp_rw [C]
      simp [pos.ne']
    apply le_antisymm (uniform_le_one k _ K0 K)
    rw [←A]
    exact complete_family_upper p k

theorem two_feedback_triples_full (N:3≤Fintype.card X) (M2:2≤Fintype.card M) :
    generalValue (X:=X) (B:=Fin 2) (M:=M) 3=1 ↔
      Fintype.card X≤2*(Fintype.card M-1) := by
  rw [value_one_iff_perfect_family 3 (by omega) N]
  constructor
  · rintro ⟨e,he⟩
    let f:=e 0;let g:=e 1
    apply triple_capacity_upper f g N M2
    apply (triple_context_iff f g).2
    intro H HH
    obtain ⟨b,hb⟩:=he H HH
    fin_cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · intro H
    obtain ⟨f,g,h⟩:=triple_capacity_attained (Classical.choice ‹Nonempty M›) H
    let e:Fin 2→X→M:=fun b=>if b=0 then f else g
    refine ⟨e,fun H HH=>?_⟩
    rcases (triple_context_iff f g).1 h H HH with F|G
    · exact ⟨0,by simpa [e] using F⟩
    · exact ⟨1,by simpa [e] using G⟩

#print axioms general_shared_upper
#print axioms general_stochastic_attained
#print axioms general_value_closed
#print axioms value_one_iff_perfect_family
#print axioms two_feedback_triples_full
end
end DecisionFeedback
