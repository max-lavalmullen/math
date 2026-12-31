import MathProofs.DecisionNoisyFeedbackWeighted
namespace DecisionNoisyFeedback
open Finset Set
noncomputable section
variable {X X' B Y M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype X'] [DecidableEq X'] [Nonempty X']
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]

/-- A map only has to be injective on each actual context, not on the whole alphabet. -/
def decodeLift (f:X→X') (H:Finset X) (z:X') : X :=
  if h:∃ x∈H,f x=z then Classical.choose h else Classical.choice inferInstance

theorem decode_lift_correct (f:X→X') (H:Finset X) (h: Set.InjOn f (H:Set X))
    (x:X) (hx:x∈H):decodeLift f H (f x)=x := by
  unfold decodeLift
  rw [dif_pos (show ∃ w∈H,f w=f x from ⟨x,hx,rfl⟩)]
  exact h (Classical.choose_spec (show ∃ w∈H,f w=f x from ⟨x,hx,rfl⟩)).1 hx
    (Classical.choose_spec (show ∃ w∈H,f w=f x from ⟨x,hx,rfl⟩)).2

def pullbackProtocol (f:X→X') (p:StochasticProtocol X' B Y M) : StochasticProtocol X B Y M where
  F H b:=p.F (H.image f) b
  E a m:=p.E (a.1,f a.2) m
  D a x:=∑ z:X',if decodeLift f a.1 z=x then p.D (a.1.image f,a.2.1,a.2.2) z else 0
  FN H b:=p.FN _ _
  FS H:=p.FS _
  EN a m:=p.EN _ _
  ES a:=p.ES _
  DN a x:=sum_nonneg fun z _=>by split <;> first | exact p.DN _ _ | norm_num
  DS a:=by
    rw [sum_comm]
    calc
      _ = ∑ z:X',p.D (a.1.image f,a.2.1,a.2.2) z := by
        apply sum_congr rfl;intro z _;simp
      _ = 1:=p.DS _

theorem pullback_decoder_lower (f:X→X') (p:StochasticProtocol X' B Y M) (H:Finset X)
    (x:X) (hx:x∈H) (h:Set.InjOn f (H:Set X)) (b:B) (m:M) :
    p.D (H.image f,b,m) (f x)≤(pullbackProtocol f p).D (H,b,m) x := by
  change _≤∑ z:X',if decodeLift f H z=x then p.D (H.image f,b,m) z else 0
  let a:X'→ℝ:=fun z=>if decodeLift f H z=x then p.D (H.image f,b,m) z else 0
  have N:∀ z∈(univ:Finset X'),0≤a z:=by
    intro z _;unfold a;split <;> first | exact p.DN _ _ | norm_num
  have K : a (f x)≤∑ z:X',a z := single_le_sum N (mem_univ (f x))
  unfold a at K
  simpa only [decode_lift_correct f H h x hx,if_pos rfl] using K

theorem pullback_payoff_lower (Q:B→Y→ℝ) (QN:∀ b y,0≤Q b y)
    (f:X→X') (p:StochasticProtocol X' B Y M) (H:Finset X) (x:X)
    (hx:x∈H) (h:Set.InjOn f (H:Set X)):
    stochPay Q p (H.image f) (f x)≤stochPay Q (pullbackProtocol f p) H x := by
  unfold stochPay
  apply sum_le_sum;intro b _
  apply sum_le_sum;intro y _
  apply sum_le_sum;intro m _
  change p.F (H.image f) b*Q b y*p.E (y,f x) m*p.D (H.image f,b,m) (f x)≤
    p.F (H.image f) b*Q b y*p.E (y,f x) m*(pullbackProtocol f p).D (H,b,m) x
  exact mul_le_mul_of_nonneg_left (pullback_decoder_lower f p H x hx h b m)
    (mul_nonneg (mul_nonneg (p.FN _ _) (QN _ _)) (p.EN _ _))

/-- A context-injective map induces an operational comparison of every success threshold. -/
theorem context_map_transfer (Q:B→Y→ℝ) (QN:∀ b y,0≤Q b y) (f:X→X')
    (C:Set (ContextPoint X)) (C':Set (ContextPoint X')) (v:ℝ)
    (valid:∀ i∈C,i.2∈i.1 ∧ Set.InjOn f (i.1:Set X) ∧ (i.1.image f,f i.2)∈C') :
    SharedFamilyPass (M:=M) Q C' v→SharedFamilyPass (M:=M) Q C v := by
  rintro ⟨U,I,p,w,WN,WS,HV⟩
  letI:=I
  refine ⟨U,I,fun u=>pullbackProtocol f (p u),w,WN,WS,fun i hi=>?_⟩
  obtain ⟨hx,h,h'⟩:=valid i hi
  exact (HV (i.1.image f,f i.2) h').trans (sum_le_sum fun u _=>
     mul_le_mul_of_nonneg_left (pullback_payoff_lower Q QN f (p u) i.1 i.2 hx h) (WN u))

#print axioms decode_lift_correct
#print axioms pullback_decoder_lower
#print axioms pullback_payoff_lower
#print axioms context_map_transfer
end
end DecisionNoisyFeedback
