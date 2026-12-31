import MathProofs.DecisionNoisyFeedbackSymmetry
import MathProofs.DecisionFeedbackRandomRows
namespace DecisionNoisyFeedback
open Finset
open DecisionFeedback (Incidence tableWeight table_weight_nonneg table_weight_sum table_expect)
noncomputable section
variable {X B Y M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Y] [DecidableEq Y]
  [Fintype M] [DecidableEq M] [Nonempty M]
structure StochasticProtocol (X B Y M : Type) [Fintype X] [Fintype B] [Fintype Y] [Fintype M] where
  F : Finset X→B→ℝ
  E : Y×X→M→ℝ
  D : Finset X×B×M→X→ℝ
  FN : ∀ H b,0≤F H b
  FS : ∀ H,∑ b,F H b=1
  EN : ∀ a z,0≤E a z
  ES : ∀ a,∑ z,E a z=1
  DN : ∀ a x,0≤D a x
  DS : ∀ a,∑ x,D a x=1

def stochPay (Q:B→Y→ℝ) (p : StochasticProtocol X B Y M) (H : Finset X) (x : X) : ℝ :=
  ∑ b,∑ y,∑ z,p.F H b*Q b y*p.E (y,x) z*p.D (H,b,z) x

abbrev Tables (X B Y M : Type) := (Finset X→B) × ((Y×X→M) × (Finset X×B×M→X))

def tableProtocol (t : Tables X B Y M) : Protocol X B Y M where
  feedback := t.1
  encoder y x := t.2.1 (y,x)
  decoder H b z := t.2.2 (H,b,z)

def protocolWeight (p : StochasticProtocol X B Y M) (t:Tables X B Y M) : ℝ :=
  tableWeight p.F t.1 * (tableWeight p.E t.2.1 * tableWeight p.D t.2.2)

theorem protocol_weight_nonneg (p : StochasticProtocol X B Y M) (t:Tables X B Y M) :
    0≤protocolWeight p t :=
  mul_nonneg (table_weight_nonneg p.F p.FN _) (mul_nonneg (table_weight_nonneg p.E p.EN _) (table_weight_nonneg p.D p.DN _))

theorem protocol_weight_sum (p : StochasticProtocol X B Y M) :
    (∑ t:Tables X B Y M,protocolWeight p t)=1 := by
  unfold protocolWeight
  simp only [Fintype.sum_prod_type,←mul_sum,table_weight_sum _ p.DS,mul_one,table_weight_sum _ p.ES,
    table_weight_sum _ p.FS]

theorem decoder_expect (p : StochasticProtocol X B Y M) (H:Finset X) (b:B) (z:M) (x:X) :
    (∑ d:Finset X×B×M→X,tableWeight p.D d*(if d (H,b,z)=x then 1 else 0))=p.D (H,b,z) x := by
  have t:=table_expect p.D p.DS (H,b,z) (fun a=>if a=x then (1:ℝ) else 0)
  rw [sum_eq_single x] at t
  · simpa using t
  · intro a _ ha;simp [ha]
  · simp

theorem pure_mixture_exact (Q:B→Y→ℝ) (p:StochasticProtocol X B Y M) (H:Finset X) (x:X) :
    stochPay Q p H x=∑ t:Tables X B Y M,protocolWeight p t*payoff Q (tableProtocol t) H x := by
  classical
  symm
  unfold protocolWeight
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,payoff,tableProtocol]
  have D (f:Finset X→B) (e:Y×X→M) :
      (∑ d:Finset X×B×M→X,tableWeight p.D d*
        (∑ y:Y,if d (H,f H,e (y,x))=x then Q (f H) y else 0)) =
      ∑ y:Y,Q (f H) y*p.D (H,f H,e (y,x)) x := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro y _
    calc
      _ = ∑ d:Finset X×B×M→X,Q (f H) y*(tableWeight p.D d*
        (if d (H,f H,e (y,x))=x then 1 else 0)) := by
        apply sum_congr rfl;intro d _;split_ifs <;> ring
      _ = _ := by rw [←mul_sum,decoder_expect]
  simp_rw [mul_assoc,←mul_sum,D]
  calc
    _ = ∑ f:Finset X→B,tableWeight p.F f*
        (∑ y:Y,Q (f H) y*(∑ z:M,p.E (y,x) z*p.D (H,f H,z) x)) := by
      apply sum_congr rfl;intro f _
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl;intro y _
      calc
        _ = Q (f H) y*(∑ e:Y×X→M,tableWeight p.E e*p.D (H,f H,e (y,x)) x) := by
          rw [mul_sum];apply sum_congr rfl;intro e _;ring
        _ = _ := by rw [table_expect p.E p.ES (y,x) (fun z=>p.D (H,f H,z) x),mul_sum]
    _ = ∑ b:B,p.F H b*(∑ y:Y,Q b y*(∑ z:M,p.E (y,x) z*p.D (H,b,z) x)) :=
      table_expect p.F p.FS H (fun b=>∑ y:Y,Q b y*(∑ z:M,p.E (y,x) z*p.D (H,b,z) x))
    _ = _ := by
      unfold stochPay
      simp_rw [mul_sum]
      apply sum_congr rfl;intro b _
      apply sum_congr rfl;intro y _
      apply sum_congr rfl;intro z _
      ring

def stochasticUniformScore {k:ℕ} (Q:B→Y→ℝ) (p:StochasticProtocol X B Y M) : ℝ :=
  (∑ i:Incidence X k,stochPay Q p i.val.1 i.val.2)/(Fintype.card (Incidence X k):ℝ)

theorem stochastic_uniform_mixture {k:ℕ} (Q:B→Y→ℝ) (p:StochasticProtocol X B Y M) :
    stochasticUniformScore (k:=k) Q p=
      ∑ t:Tables X B Y M,protocolWeight p t*uniformScore (k:=k) Q (tableProtocol t) := by
  unfold stochasticUniformScore uniformScore
  simp_rw [pure_mixture_exact Q p]
  rw [sum_comm,sum_div]
  simp_rw [←mul_sum,mul_div_assoc]
  rfl

theorem stochastic_upper (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y) (p:StochasticProtocol X B Y M)
    (k:ℕ) (K:0<k) :
    stochasticUniformScore (k:=k) Q p≤bestValue (X:=X) (M:=M) Q k := by
  rw [stochastic_uniform_mixture]
  calc
    _ ≤ ∑ t:Tables X B Y M,protocolWeight p t*bestValue (X:=X) (M:=M) Q k :=
      sum_le_sum fun t _=>mul_le_mul_of_nonneg_left (pure_noisy_upper Q N (tableProtocol t) k K) (protocol_weight_nonneg p t)
    _ = _ := by rw [←sum_mul,protocol_weight_sum,one_mul]

def pureStochastic (p:Protocol X B Y M) : StochasticProtocol X B Y M where
  F H b := if b=p.feedback H then 1 else 0
  E a z := if z=p.encoder a.1 a.2 then 1 else 0
  D a x := if x=p.decoder a.1 a.2.1 a.2.2 then 1 else 0
  FN := by intro _ _;split_ifs <;> positivity
  FS := by intro;simp
  EN := by intro _ _;split_ifs <;> positivity
  ES := by intro _;simp
  DN := by intro _ _;split_ifs <;> positivity
  DS := by intro;simp

theorem pureStochastic_pay (Q:B→Y→ℝ) (p:Protocol X B Y M) (H:Finset X) (x:X) :
    stochPay Q (pureStochastic p) H x=payoff Q p H x := by
  unfold stochPay pureStochastic payoff
  simp only
  rw [sum_eq_single (p.feedback H)]
  · simp only [if_pos rfl,one_mul]
    apply sum_congr rfl;intro y _
    rw [sum_eq_single (p.encoder y x)]
    · by_cases h:p.decoder H (p.feedback H) (p.encoder y x)=x
      · simp [h]
      · simp [h,Ne.symm h]
    · intro z _ hz;simp [hz]
    · simp
  · intro b _ hb;simp [hb]
  · simp

theorem stochastic_attained (Q:B→Y→ℝ) (k:ℕ) :
    ∃ p:Equiv.Perm X→StochasticProtocol X B Y M,
      ∀ i:Incidence X k,
        (∑ σ,stochPay Q (p σ) i.val.1 i.val.2)/(Fintype.card (Equiv.Perm X):ℝ)=
          bestValue (X:=X) (M:=M) Q k := by
  obtain ⟨p,E⟩:=pure_noisy_attained (X:=X) (M:=M) Q k
  refine ⟨fun σ=>pureStochastic (transported p σ),fun i=>?_⟩
  simp_rw [pureStochastic_pay]
  exact E i

theorem shared_upper {S : Type} [Fintype S] (Q:B→Y→ℝ) (N:∀ b y,0≤Q b y)
    (p:S→StochasticProtocol X B Y M) (w:S→ℝ)
    (WN:∀ s,0≤w s) (WS:∑ s,w s=1) (k:ℕ) (K:0<k) (I:Nonempty (Incidence X k))
    (R:ℝ) (H:∀ i:Incidence X k,R≤∑ s,w s*stochPay Q (p s) i.val.1 i.val.2) :
    R≤bestValue (X:=X) (M:=M) Q k := by
  letI : Nonempty (Incidence X k):=I
  have nc : 0<Fintype.card (Incidence X k) := Fintype.card_pos
  have pos : 0<(Fintype.card (Incidence X k):ℝ):=by exact_mod_cast nc
  have A : R≤(∑ i:Incidence X k,∑ s,w s*stochPay Q (p s) i.val.1 i.val.2)/
    (Fintype.card (Incidence X k):ℝ) := by
    apply (le_div_iff₀ pos).2
    calc
      _ = ∑ i:Incidence X k,R := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i _=>H i
  have E : (∑ i:Incidence X k,∑ s,w s*stochPay Q (p s) i.val.1 i.val.2)/
    (Fintype.card (Incidence X k):ℝ)=∑ s,w s*stochasticUniformScore (k:=k) Q (p s) := by
    rw [sum_comm,sum_div]
    simp_rw [←mul_sum,mul_div_assoc]
    rfl
  rw [E] at A
  apply A.trans
  calc
    _ ≤ ∑ s,w s*bestValue (X:=X) (M:=M) Q k :=
      sum_le_sum fun s _=>mul_le_mul_of_nonneg_left (stochastic_upper Q N (p s) k K) (WN s)
    _ = _ := by rw [←sum_mul,WS,one_mul]

#print axioms pureStochastic_pay
#print axioms stochastic_attained
#print axioms shared_upper
#print axioms pure_mixture_exact
#print axioms stochastic_uniform_mixture
#print axioms stochastic_upper
end
end DecisionNoisyFeedback
