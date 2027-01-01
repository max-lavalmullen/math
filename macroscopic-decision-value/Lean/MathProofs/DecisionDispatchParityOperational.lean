import MathProofs.DecisionDispatchParityLaw
import MathProofs.DecisionDispatchExactValue
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem fact_score_even (r d:ℝ) (x:J→Bool):
    factScore r d (fun i=> !(x i))=factScore r d x := by
  unfold factScore factMagnitude
  simp_rw [bit_sign_not,sum_neg_distrib,abs_neg]
theorem walsh_signed_facts (S:Finset J) (s:J→ℝ) (hs:∀ i,s i=1∨s i= -1) (F:Ω→J→Bool) (ω:Ω):
    walsh S (signFacts s F ω)=(∏ i ∈ S,s i)*walsh S (F ω) := by
  unfold walsh
  simp_rw [sign_facts_value s hs F ω,prod_mul_distrib]
theorem fact_score_constant_coeff (r d:ℝ):
    walshCoeff (factScore (J:=J) r d) ∅=iidSlice (J:=J) r d := by
  unfold walshCoeff iidSlice uniformFacts factScore factMagnitude walsh
  simp_rw [prod_empty,mul_one]
  rw [sum_div]
  apply sum_congr rfl;intro x _;ring
/-- Exact parity envelope for the noisy-query task under all proper even
moment constraints and unbiased one-coordinate facts. -/
theorem high_order_dispatch_upper (μ:Ω→ℝ) (F:Ω→J→Bool) (r d:ℝ)
    (hn:0<Fintype.card J) (mass:d+(Fintype.card J:ℝ)*r=1)
    (μn:∀ ω,0≤μ ω) (μs:∑ ω,μ ω=1)
    (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0)
    (mom:∀ S:Finset J,S.Nonempty→S≠univ→Even S.card→∑ ω,μ ω*walsh S (F ω)=0)
    (e:J→Ω→Bool) (dec:J→Bool→Bool):
    dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec≤
      (1+iidSlice (J:=J) r d+|walshCoeff (factScore (J:=J) r d) univ|)/2 := by
  obtain ⟨s,hs,H⟩:=pure_formula_dominance μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun ω i=>F ω i) e dec μn fair
  rw [symmetric_envelope_slice μ F s hs r d hn] at H
  have M (S:Finset J) (hS:S.Nonempty) (hU:S≠univ) (ev:Even S.card):
      ∑ ω,μ ω*walsh S (signFacts s F ω)=0 := by
    simp_rw [walsh_signed_facts S s hs F]
    calc
      _ = (∏ i ∈ S,s i)*(∑ ω,μ ω*walsh S (F ω)):=by
        rw [mul_sum];apply sum_congr rfl;intro ω _;ring
      _=0:=by rw [mom S hS hU ev,mul_zero]
  have C:=even_payoff_parity_upper μ (signFacts s F) (factScore r d) hn μn μs (fact_score_even r d) M
  rw [fact_score_constant_coeff] at C
  change (∑ ω,μ ω*sliceScore (Fintype.card J:ℝ) r d (factMagnitude (signFacts s F ω))) ≤ iidSlice (J:=J) r d+|walshCoeff (factScore (J:=J) r d) univ| at C
  simp_rw [signed_magnitude_formula s hs F] at C
  rw [dispatch_success_corr μ _ _ F e dec μs (uniform_query_normalized hn) (symmetric_query_normalized r d mass)]
  linarith
theorem high_order_dispatch_attained (r d:ℝ) (hn:1<Fintype.card J)
    (mass:d+(Fintype.card J:ℝ)*r=1):
    ∃ c:ℝ, |c|≤1 ∧ (∀ x:J→Bool,0≤parityLaw c x) ∧
      (∑ x:J→Bool,parityLaw c x)=1 ∧
      (∀ S:Finset J,S.Nonempty→S≠univ→∑ x:J→Bool,parityLaw c x*walsh S x=0) ∧
      ∃ (e:J→(J→Bool)→Bool) (dec:J→Bool→Bool),
        dispatchSuccess (parityLaw c) (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun x i=>x i) e dec =
          (1+iidSlice (J:=J) r d+|walshCoeff (factScore (J:=J) r d) univ|)/2 := by
  obtain ⟨c,hc,H⟩:=parity_law_attains (factScore (J:=J) r d)
  have hp:0<Fintype.card J:=by omega
  have S:=parity_law_mass (J:=J) c hp
  have fair (i:J):∑ x:J→Bool,parityLaw c x*bitSign (x i)=0 := by
    have ne:({i}:Finset J)≠univ:=by
      intro h;have C:=congrArg Finset.card h;simp at C;omega
    simpa [walsh] using parity_law_proper_moment c {i} (singleton_nonempty i) ne
  let s:J→ℝ:=fun _=>1
  have hs:∀ i,s i=1∨s i= -1:=fun _=>Or.inl rfl
  refine ⟨c,hc,parity_law_nonneg c hc,S,fun T hn hU=>parity_law_proper_moment c T hn hU,
    bestEncoder (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) (fun (x:J→Bool) i=>x i) s,signDecoder s,?_⟩
  rw [dispatch_success_corr _ _ _ _ _ _ S (uniform_query_normalized hp) (symmetric_query_normalized r d mass),
      sign_formula_attained _ _ _ _ s hs fair,symmetric_envelope_slice _ _ s hs r d hp]
  simp only [s,one_mul]
  change (1+(∑ x:J→Bool,parityLaw c x*factScore r d x))/2=_
  rw [H,fact_score_constant_coeff]
  ring
#print axioms fact_score_even
#print axioms walsh_signed_facts
#print axioms fact_score_constant_coeff
#print axioms high_order_dispatch_upper
#print axioms high_order_dispatch_attained
end
end DecisionDispatch
