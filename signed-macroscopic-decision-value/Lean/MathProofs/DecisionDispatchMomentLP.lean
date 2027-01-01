import MathProofs.DecisionDispatchParityOperational
import MathProofs.DecisionDispatchKnownRandom
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
/-- A finite family of vanishing Walsh constraints. It may contain only
selected subsets; all singleton moments are required by the sign-decoder upper bound. -/
def WalshClass (A:Finset (Finset J)) (μ:Ω→ℝ) (F:Ω→J→Bool):Prop:=
  (∀ i,0≤μ i) ∧ (∑ i,μ i=1) ∧
  (∀ S∈A,∑ i,μ i*walsh S (F i)=0)
def pushFacts (μ:Ω→ℝ) (F:Ω→J→Bool) (x:J→Bool):ℝ:=
  ∑ i,if F i=x then μ i else 0
theorem push_facts_expect (μ:Ω→ℝ) (F:Ω→J→Bool) (g:(J→Bool)→ℝ):
    (∑ x:J→Bool,pushFacts μ F x*g x)=∑ i,μ i*g (F i) := by
  classical
  unfold pushFacts
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [sum_eq_single (F i)]
  · simp
  · intro x _ hx;simp [Ne.symm hx]
  · simp
theorem push_facts_class (A:Finset (Finset J)) (μ:Ω→ℝ) (F:Ω→J→Bool)
    (H:WalshClass A μ F):WalshClass A (pushFacts μ F) (fun x i=>x i) := by
  obtain ⟨hn,hm,hz⟩:=H
  refine ⟨fun x=>sum_nonneg fun i _=>by split <;> simp_all,?_,?_⟩
  · have E:=push_facts_expect μ F (fun _=>1)
    simpa [hm] using E
  · intro S hS
    exact (push_facts_expect μ F (walsh S)).trans (hz S hS)
theorem signed_facts_class (A:Finset (Finset J)) (μ:Ω→ℝ) (F:Ω→J→Bool) (s:J→ℝ)
    (hs:∀ i,s i=1∨s i= -1) (H:WalshClass A μ F):
    WalshClass A μ (signFacts s F) := by
  obtain ⟨hn,hm,hz⟩:=H
  refine ⟨hn,hm,?_⟩
  intro S hS
  simp_rw [walsh_signed_facts S s hs F]
  calc
    _=(∏ i∈S,s i)*(∑ j,μ j*walsh S (F j)):=by
      rw [mul_sum];apply sum_congr rfl;intro j _;ring
    _=0:=by rw [hz S hS,mul_zero]
/-- For every class of vanishing moments including singletons, favorable
known-law noisy-query success is bounded by the corresponding linear score
optimization on fact masses. Redundant latent labels do not improve this bound. -/
theorem moment_LP_upper (A:Finset (Finset J)) (sing:∀ i,{i}∈A) (μ:Ω→ℝ) (F:Ω→J→Bool)
    (r d B:ℝ) (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1)
    (H:WalshClass A μ F)
    (LP:∀ p:(J→Bool)→ℝ,WalshClass A p (fun x i=>x i)→∑ x,p x*factScore r d x≤B)
    (e:J→Ω→Bool) (dec:J→Bool→Bool):
    dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec≤(1+B)/2 := by
  obtain ⟨mn,ms,mz⟩:=H
  have fair(i:J):∑ ω,μ ω*bitSign (F ω i)=0:=by simpa [walsh] using mz {i} (sing i)
  obtain ⟨s,hs,U⟩:=pure_formula_dominance μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec mn fair
  rw [symmetric_envelope_slice μ F s hs r d hn] at U
  have C:=LP (pushFacts μ (signFacts s F)) (push_facts_class A μ (signFacts s F) (signed_facts_class A μ F s hs ⟨mn,ms,mz⟩))
  rw [push_facts_expect] at C
  unfold factScore at C
  simp_rw [signed_magnitude_formula s hs F] at C
  rw [dispatch_success_corr μ _ _ F e dec ms (uniform_query_normalized hn) (symmetric_query_normalized r d mass)]
  linarith
/-- Every feasible fact mass attains its score by a deterministic sign decoder and
optimal sign encoder, with no assumption of exchangeability. -/
theorem moment_LP_attained (A:Finset (Finset J)) (sing:∀ i,{i}∈A) (p:(J→Bool)→ℝ)
    (r d:ℝ) (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1)
    (H:WalshClass A p (fun x i=>x i)):
    ∃ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),
      dispatchSuccess p (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec=
        (1+∑ x,p x*factScore r d x)/2 := by
  obtain ⟨mn,ms,mz⟩:=H
  have fair(i:J):∑ x,p x*bitSign (x i)=0:=by simpa [walsh] using mz {i} (sing i)
  let s:J→ℝ:=fun _=>1
  have hs:∀ i,s i=1∨s i= -1:=fun _=>Or.inl rfl
  refine ⟨bestEncoder (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun (x:J→Bool) i=>x i) s,signDecoder s,?_⟩
  rw [dispatch_success_corr _ _ _ _ _ _ ms (uniform_query_normalized hn) (symmetric_query_normalized r d mass),
      sign_formula_attained _ _ _ _ s hs fair,symmetric_envelope_slice _ _ s hs r d hn]
  simp only [s,one_mul,factScore,factMagnitude]
#print axioms push_facts_expect
#print axioms push_facts_class
#print axioms signed_facts_class
#print axioms moment_LP_upper
#print axioms moment_LP_attained
end
end DecisionDispatch
