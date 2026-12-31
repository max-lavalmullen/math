import MathProofs.DecisionFeedbackCoverage
import MathProofs.DecisionFeedbackRandomRows
namespace DecisionFeedback
open Finset
noncomputable section
variable {X B M : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype M] [DecidableEq M] [Nonempty M]

structure StochasticProtocol (X B M : Type) [Fintype X] [Fintype B] [Fintype M] where
  F : Finset X→B→ℝ
  E : B×X→M→ℝ
  D : Finset X×B×M→X→ℝ
  FN : ∀ H b,0≤F H b
  FS : ∀ H,∑ b,F H b=1
  EN : ∀ a z,0≤E a z
  ES : ∀ a,∑ z,E a z=1
  DN : ∀ a x,0≤D a x
  DS : ∀ a,∑ x,D a x=1

def stochPay (p : StochasticProtocol X B M) (H : Finset X) (x : X) : ℝ :=
  ∑ b,∑ z,p.F H b*p.E (b,x) z*p.D (H,b,z) x

abbrev Tables (X B M : Type) := (Finset X→B) × ((B×X→M) × (Finset X×B×M→X))

def tableProtocol (t : Tables X B M) : Protocol X B M where
  feedback := t.1
  encoder b x := t.2.1 (b,x)
  decoder H b z := t.2.2 (H,b,z)

def protocolWeight (p : StochasticProtocol X B M) (t:Tables X B M) : ℝ :=
  tableWeight p.F t.1 * (tableWeight p.E t.2.1 * tableWeight p.D t.2.2)

theorem protocol_weight_nonneg (p : StochasticProtocol X B M) (t:Tables X B M) :
    0≤protocolWeight p t :=
  mul_nonneg (table_weight_nonneg p.F p.FN _) (mul_nonneg (table_weight_nonneg p.E p.EN _) (table_weight_nonneg p.D p.DN _))

theorem protocol_weight_sum (p : StochasticProtocol X B M) :
    (∑ t:Tables X B M,protocolWeight p t)=1 := by
  unfold protocolWeight
  simp only [Fintype.sum_prod_type,←mul_sum,table_weight_sum _ p.DS,mul_one,table_weight_sum _ p.ES,
    table_weight_sum _ p.FS]

theorem decoder_expect (p : StochasticProtocol X B M) (H:Finset X) (b:B) (z:M) (x:X) :
    (∑ d:Finset X×B×M→X,tableWeight p.D d*(if d (H,b,z)=x then 1 else 0))=p.D (H,b,z) x := by
  have t:=table_expect p.D p.DS (H,b,z) (fun a=>if a=x then (1:ℝ) else 0)
  rw [sum_eq_single x] at t
  · simpa using t
  · intro a _ ha;simp [ha]
  · simp

theorem pure_mixture_exact (p : StochasticProtocol X B M) (H:Finset X) (x:X) :
    stochPay p H x=∑ t:Tables X B M,protocolWeight p t*payoff (tableProtocol t) H x := by
  classical
  symm
  unfold protocolWeight
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,payoff,decoded,tableProtocol]
  simp_rw [mul_assoc,←mul_sum,decoder_expect]
  -- F, E row choices are sampled independently before nature; marginalize
  -- first the encoder's selected row and then the feedback row.
  calc
    _ = ∑ f:Finset X→B,tableWeight p.F f*(∑ z:M,p.E (f H,x) z*p.D (H,f H,z) x) := by
      apply sum_congr rfl;intro f _
      congr 1
      exact table_expect p.E p.ES (f H,x) (fun z=>p.D (H,f H,z) x)
    _ = ∑ b:B,p.F H b*(∑ z:M,p.E (b,x) z*p.D (H,b,z) x) :=
      table_expect p.F p.FS H (fun b=>∑ z:M,p.E (b,x) z*p.D (H,b,z) x)
    _ = _ := by
      unfold stochPay
      simp_rw [mul_sum]
      apply sum_congr rfl;intro b _
      apply sum_congr rfl;intro z _
      ring

def stochasticUniformScore {k:ℕ} (p:StochasticProtocol X B M) : ℝ :=
  (∑ i:Incidence X k,stochPay p i.val.1 i.val.2)/(Fintype.card (Incidence X k):ℝ)

theorem stochastic_uniform_mixture {k:ℕ} (p:StochasticProtocol X B M) :
    stochasticUniformScore (k:=k) p=
      ∑ t:Tables X B M,protocolWeight p t*uniformScore (k:=k) (tableProtocol t) := by
  unfold stochasticUniformScore uniformScore
  simp_rw [pure_mixture_exact p]
  rw [sum_comm,sum_div]
  simp_rw [←mul_sum,mul_div_assoc]
  rfl

theorem stochastic_upper (p:StochasticProtocol X B M) (h:ℕ) (K:h+1≤Fintype.card X)
    (CAP:h+1≤2 ∨ Fintype.card M≤2) :
    stochasticUniformScore (k:=h+1) p≤exactValue (Fintype.card X) (Fintype.card (B→M)) h := by
  rw [stochastic_uniform_mixture]
  calc
    _ ≤ ∑ t:Tables X B M,protocolWeight p t*exactValue (Fintype.card X) (Fintype.card (B→M)) h :=
      sum_le_sum fun t _=>mul_le_mul_of_nonneg_left (uniform_upper (tableProtocol t) h K CAP) (protocol_weight_nonneg p t)
    _ = _ := by rw [←sum_mul,protocol_weight_sum,one_mul]

def pureStochastic (p:Protocol X B M) : StochasticProtocol X B M where
  F H b := if b=p.feedback H then 1 else 0
  E a z := if z=p.encoder a.1 a.2 then 1 else 0
  D a x := if x=p.decoder a.1 a.2.1 a.2.2 then 1 else 0
  FN := by intro _ _;split_ifs <;> positivity
  FS := by intro;simp
  EN := by intro _ _;split_ifs <;> positivity
  ES := by intro;simp
  DN := by intro _ _;split_ifs <;> positivity
  DS := by intro;simp

theorem pureStochastic_pay (p:Protocol X B M) (H:Finset X) (x:X) :
    stochPay (pureStochastic p) H x=payoff p H x := by
  unfold stochPay pureStochastic payoff decoded
  simp only
  rw [sum_eq_single (p.feedback H)]
  · simp only [if_pos rfl,one_mul]
    rw [sum_eq_single (p.encoder (p.feedback H) x)]
    · simp [eq_comm]
    · intro z _ hz;simp [hz]
    · simp
  · intro b _ hb;simp [hb]
  · simp

theorem stochastic_attained (h:ℕ) (K:h+1≤Fintype.card X) (CAP:h+1≤2 ∨ Fintype.card M≤2) :
    ∃ p:Equiv.Perm X→StochasticProtocol X B M,
      ∀ i:Incidence X (h+1),
        (∑ σ,stochPay (p σ) i.val.1 i.val.2)/(Fintype.card (Equiv.Perm X):ℝ)=
          exactValue (Fintype.card X) (Fintype.card (B→M)) h := by
  obtain ⟨p,E⟩:=uniform_attained (X:=X) (B:=B) (M:=M) h K CAP
  refine ⟨fun σ=>pureStochastic (transported p σ),fun i=>?_⟩
  simp_rw [pureStochastic_pay]
  rw [actual_uniform_seed p i,E]

/-- Arbitrary finite independent shared seed and arbitrary stochastic local rows.
Nature chooses an incidence before the seed. Uniform incidence is a sharp
upper bound on the worst-incidence guarantee in the capped cases. -/
theorem shared_upper {S : Type} [Fintype S] (p:S→StochasticProtocol X B M) (w:S→ℝ)
    (WN:∀ s,0≤w s) (WS:∑ s,w s=1) (h:ℕ) (K:h+1≤Fintype.card X)
    (CAP:h+1≤2 ∨ Fintype.card M≤2) (R:ℝ)
    (H:∀ i:Incidence X (h+1),R≤∑ s,w s*stochPay (p s) i.val.1 i.val.2) :
    R≤exactValue (Fintype.card X) (Fintype.card (B→M)) h := by
  have nc : 0<Fintype.card (Incidence X (h+1)) := by
    rw [incidence_card];exact Nat.mul_pos (Nat.choose_pos K) (by omega)
  have pos : 0<(Fintype.card (Incidence X (h+1)):ℝ):=by exact_mod_cast nc
  have A : R≤(∑ i:Incidence X (h+1),∑ s,w s*stochPay (p s) i.val.1 i.val.2)/
    (Fintype.card (Incidence X (h+1)):ℝ) := by
    apply (le_div_iff₀ pos).2
    calc
      _ = ∑ i:Incidence X (h+1),R := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i _=>H i
  have E : (∑ i:Incidence X (h+1),∑ s,w s*stochPay (p s) i.val.1 i.val.2)/
    (Fintype.card (Incidence X (h+1)):ℝ)=∑ s,w s*stochasticUniformScore (k:=h+1) (p s) := by
    rw [sum_comm,sum_div]
    simp_rw [←mul_sum,mul_div_assoc]
    rfl
  rw [E] at A
  apply A.trans
  calc
    _ ≤ ∑ s,w s*exactValue (Fintype.card X) (Fintype.card (B→M)) h :=
      sum_le_sum fun s _=>mul_le_mul_of_nonneg_left (stochastic_upper (p s) h K CAP) (WN s)
    _ = _ := by rw [←sum_mul,WS,one_mul]

#print axioms pure_mixture_exact
#print axioms stochastic_upper
#print axioms stochastic_attained
#print axioms shared_upper
end
end DecisionFeedback
