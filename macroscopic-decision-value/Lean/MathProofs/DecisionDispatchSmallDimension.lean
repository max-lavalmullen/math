import MathProofs.DecisionDispatchParityOperational
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem small_even_moment (μ:Ω→ℝ) (F:Ω→J→Bool) (s:J→ℝ)
    (hs:∀ i,s i=1∨s i= -1) (hn:Fintype.card J≤3)
    (hc:∀ i j,(∑ ω,μ ω*bitSign (F ω i)*bitSign (F ω j))=if i=j then 1 else 0)
    (S:Finset J) (hS:S.Nonempty) (ev:Even S.card):
    (∑ ω,μ ω*walsh S (signFacts s F ω))=0 := by
  have U:S.card≤Fintype.card J:=card_le_univ _
  have P:0<S.card:=card_pos.mpr hS
  have C:S.card=2:=by rcases ev with ⟨k,hk⟩;omega
  obtain ⟨i,j,hij,rfl⟩:=card_eq_two.mp C
  simp_rw [walsh_signed_facts _ s hs F]
  have E:(∑ ω,μ ω*((∏ i∈{i,j},s i)*walsh {i,j} (F ω)))=
      (∏ i∈{i,j},s i)*(∑ ω,μ ω*bitSign (F ω i)*bitSign (F ω j)):=by
    rw [mul_sum];apply sum_congr rfl;intro ω _
    have H:walsh {i,j} (F ω)=bitSign (F ω i)*bitSign (F ω j):=by unfold walsh;rw [prod_insert (by simp [hij]),prod_singleton]
    rw [H];ring
  rw [E,hc,if_neg hij,mul_zero]
theorem small_pairwise_iid_bound (μ:Ω→ℝ) (F:Ω→J→Bool) (r d:ℝ)
    (hp:0<Fintype.card J) (hn:Fintype.card J≤3)
    (mass:d+(Fintype.card J:ℝ)*r=1)
    (μn:∀ ω,0≤μ ω) (μs:∑ ω,μ ω=1)
    (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0)
    (hc:∀ i j,(∑ ω,μ ω*bitSign (F ω i)*bitSign (F ω j))=if i=j then 1 else 0)
    (e:J→Ω→Bool) (dec:J→Bool→Bool):
    dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec≤
      (1+iidSlice (J:=J) r d)/2 := by
  obtain ⟨s,hs,H⟩:=pure_formula_dominance μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec μn fair
  rw [symmetric_envelope_slice μ F s hs r d hp] at H
  have M:=small_even_moment μ F s hs hn hc
  have C:=even_payoff_top_parity μ (signFacts s F) (factScore r d) hp μs (fact_score_even r d)
    (fun S hn _ ev=>M S hn ev)
  have Z:walshCoeff (factScore (J:=J) r d) univ*(∑ ω,μ ω*walsh univ (signFacts s F ω))=0:=by
    rcases Nat.even_or_odd (Fintype.card J) with ev|od
    · rw [M univ (by exact univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hp)) (by simpa using ev),mul_zero]
    · rw [odd_walsh_zero _ _ (fact_score_even r d) (by simpa using od),zero_mul]
  rw [Z,add_zero,fact_score_constant_coeff] at C
  change (∑ ω,μ ω*sliceScore (Fintype.card J:ℝ) r d (factMagnitude (signFacts s F ω))) = iidSlice (J:=J) r d at C
  simp_rw [signed_magnitude_formula s hs F] at C
  rw [dispatch_success_corr μ _ _ F e dec μs (uniform_query_normalized hp) (symmetric_query_normalized r d mass)]
  linarith
#print axioms small_even_moment
#print axioms small_pairwise_iid_bound
end
end DecisionDispatch
