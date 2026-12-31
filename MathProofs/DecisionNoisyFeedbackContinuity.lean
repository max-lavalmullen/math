import MathProofs.DecisionNoisyFeedbackGraphSymmetry
namespace DecisionNoisyFeedback
open Finset
noncomputable section
variable {X B Y M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]

theorem event_difference_bound (a:Y→ℝ) (P:Y→Prop) [DecidablePred P] (Z:∑ y,a y=0) :
    |∑ y,if P y then a y else 0|≤(∑ y,|a y|)/2 := by
  let l:Y→ℝ:=fun y=>if P y then a y else 0
  let r:Y→ℝ:=fun y=>if P y then 0 else a y
  have E:(∑ y,l y)+(∑ y,r y)=0:=by
    rw [←sum_add_distrib,←Z]
    apply sum_congr rfl;intro y _;dsimp [l,r];split_ifs <;> ring
  have A:(∑ y,|l y|)+(∑ y,|r y|)=∑ y,|a y|:=by
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro y _;dsimp [l,r];split_ifs <;> simp
  have L:=abs_sum_le_sum_abs (s:=univ) l
  have R:=abs_sum_le_sum_abs (s:=univ) r
  have N:(∑ y,r y)=-(∑ y,l y):=by linarith
  rw [N,abs_neg] at R
  change |∑ y,l y|≤_
  linarith

theorem pure_channel_lipschitz (Q R:B→Y→ℝ) (QS:∀ b,∑ y,Q b y=1) (RS:∀ b,∑ y,R b y=1)
    (ε:ℝ) (D:∀ b,(∑ y,|Q b y-R b y|)/2≤ε) (p:Protocol X B Y M) (H:Finset X) (x:X) :
    |payoff Q p H x-payoff R p H x|≤ε := by
  let b:=p.feedback H
  let P:Y→Prop:=fun y=>p.decoder H b (p.encoder y x)=x
  have S:(∑ y,(Q b y-R b y))=0:=by rw [sum_sub_distrib,QS,RS,sub_self]
  have E:payoff Q p H x-payoff R p H x=∑ y,if P y then Q b y-R b y else 0:=by
    unfold payoff
    rw [←sum_sub_distrib]
    apply sum_congr rfl;intro y _;dsimp [P,b];split_ifs <;> ring
  rw [E]
  exact (event_difference_bound (fun y=>Q b y-R b y) P S).trans (D b)

theorem stochastic_channel_lipschitz (Q R:B→Y→ℝ) (QS:∀ b,∑ y,Q b y=1) (RS:∀ b,∑ y,R b y=1)
    (ε:ℝ) (D:∀ b,(∑ y,|Q b y-R b y|)/2≤ε) (p:StochasticProtocol X B Y M) (H:Finset X) (x:X) :
    |stochPay Q p H x-stochPay R p H x|≤ε := by
  rw [pure_mixture_exact,pure_mixture_exact,←sum_sub_distrib]
  simp_rw [←mul_sub]
  calc
    _≤∑ t:Tables X B Y M,|protocolWeight p t*(payoff Q (tableProtocol t) H x-payoff R (tableProtocol t) H x)| :=
      abs_sum_le_sum_abs _ _
    _≤∑ t:Tables X B Y M,protocolWeight p t*ε := by
      apply sum_le_sum;intro t _
      rw [abs_mul,abs_of_nonneg (protocol_weight_nonneg p t)]
      exact mul_le_mul_of_nonneg_left (pure_channel_lipschitz Q R QS RS ε D _ _ _) (protocol_weight_nonneg p t)
    _=ε:=by rw [←sum_mul,protocol_weight_sum,one_mul]

theorem family_channel_transfer (Q R:B→Y→ℝ) (QS:∀ b,∑ y,Q b y=1) (RS:∀ b,∑ y,R b y=1)
    (ε:ℝ) (D:∀ b,(∑ y,|Q b y-R b y|)/2≤ε) (C:Set (ContextPoint X)) (v:ℝ):
    SharedFamilyPass (M:=M) Q C v→SharedFamilyPass (M:=M) R C (v-ε) := by
  rintro ⟨U,I,p,w,WN,WS,HP⟩
  letI:=I
  refine ⟨U,I,p,w,WN,WS,fun i hi=>?_⟩
  have H:=HP i hi
  have J (u:U):stochPay Q (p u) i.1 i.2≤stochPay R (p u) i.1 i.2+ε:=by
    have J:stochPay Q (p u) i.1 i.2-stochPay R (p u) i.1 i.2≤ε:=
      (le_abs_self _).trans (stochastic_channel_lipschitz Q R QS RS ε D _ _ _)
    linarith
  have S:=sum_le_sum (s:=univ) (fun u _=>mul_le_mul_of_nonneg_left (J u) (WN u))
  simp_rw [mul_add,sum_add_distrib,←sum_mul,WS,one_mul] at S
  linarith

theorem edge_channel_transfer (Q R:B→Y→ℝ) (QS:∀ b,∑ y,Q b y=1) (RS:∀ b,∑ y,R b y=1)
    (ε:ℝ) (D:∀ b,(∑ y,|Q b y-R b y|)/2≤ε) (E:X→X→Prop) (v:ℝ):
    SharedEdgePass (M:=M) Q E v→SharedEdgePass (M:=M) R E (v-ε) := by
  rintro ⟨U,I,p,w,WN,WS,HP⟩
  letI:=I
  refine ⟨U,I,p,w,WN,WS,fun x z hz=>?_⟩
  have H:=HP x z hz
  have J (u:U) (a:X):stochPay Q (p u) {x,z} a≤stochPay R (p u) {x,z} a+ε:=by
    have J:stochPay Q (p u) {x,z} a-stochPay R (p u) {x,z} a≤ε:=
      (le_abs_self _).trans (stochastic_channel_lipschitz Q R QS RS ε D _ _ _)
    linarith
  have S:=sum_le_sum (s:=univ) (fun u _=>mul_le_mul_of_nonneg_left
    (add_le_add (J u x) (J u z)) (WN u))
  simp_rw [mul_add,sum_add_distrib,←sum_mul,WS,one_mul] at S
  simp_rw [mul_add,←sum_div,sum_add_distrib] at H ⊢
  linarith

#print axioms event_difference_bound
#print axioms pure_channel_lipschitz
#print axioms stochastic_channel_lipschitz
#print axioms family_channel_transfer
#print axioms edge_channel_transfer
end
end DecisionNoisyFeedback
