import MathProofs.DecisionDispatchSliceReduction
import MathProofs.DecisionDispatchPairwiseMoment
import MathProofs.DecisionDispatchSharpTail
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem uniform_query_normalized (hn:0<Fintype.card J) :
    (∑ _i:J,1/(Fintype.card J:ℝ))=1 := by
  have hp:0<(Fintype.card J:ℝ):=by exact_mod_cast hn
  simp only [sum_const,card_univ,nsmul_eq_mul]
  field_simp
theorem symmetric_query_normalized (r d:ℝ)
    (mass:d+(Fintype.card J:ℝ)*r=1) (i:J) :
    (∑ y,symmetricQuery r d i y)=1 := by
  unfold symmetricQuery
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have H:(∑ y:J,if i=y then d else 0)=d:=by
    rw [sum_eq_single i]
    · simp
    · intro b _ h;simp [Ne.symm h]
    · simp
  rw [H];linarith
theorem signed_abs_bound (x:J→ℝ) (hx:∀ i,x i=1∨x i= -1) :
    |∑ i,x i|≤(Fintype.card J:ℝ) := by
  calc
    _ ≤ ∑ i,|x i|:=abs_sum_le_sum_abs _ _
    _ = _ := by
      have H (i:J):|x i|=1:=by rcases hx i with h|h <;> rw [h] <;> norm_num
      simp_rw [H,sum_const,card_univ,nsmul_eq_mul,mul_one]
theorem signed_gap (x:J→ℝ) (hx:∀ i,x i=1∨x i= -1) :
    |∑ i,x i|=(Fintype.card J:ℝ)∨|∑ i,x i|≤(Fintype.card J:ℝ)-2 := by
  classical
  let n:ℝ:=Fintype.card J
  have np:0≤n:=by unfold n;positivity
  by_cases pos:∀ i,x i=1
  · left;simp_rw [pos,sum_const,card_univ,nsmul_eq_mul,mul_one];exact abs_of_nonneg np
  by_cases neg:∀ i,x i= -1
  · left;simp_rw [neg,sum_const,card_univ,nsmul_eq_mul];rw [mul_neg_one,abs_neg,abs_of_nonneg np]
  push_neg at pos neg
  obtain ⟨i,hi⟩:=pos
  obtain ⟨j,hj⟩:=neg
  have A:x i= -1:=(hx i).resolve_left hi
  have B:x j=1:=(hx j).resolve_right hj
  have bound (z:J→ℝ) (hz:∀ k,z k=1∨z k= -1) (k:J) (hk:z k= -1) :
      (∑ l,z l)≤n-2 := by
    calc
      _ ≤ ∑ l:J,(1-(if l=k then (2:ℝ) else 0)):=by
        apply sum_le_sum;intro l _
        by_cases h:l=k
        · subst l;norm_num [hk]
        · simp [h];rcases hz l with e|e <;> linarith
      _ =_:=by
        rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
        congr 1
        rw [sum_eq_single k]
        · simp
        · intro l _ h;simp [h]
        · simp
  have C:=bound x hx i A
  have D:=bound (fun l=> -x l) (fun l=>by rcases hx l with h|h <;> simp [h]) j (by simp [B])
  rw [sum_neg_distrib] at D
  right;exact abs_le.mpr ⟨by linarith, C⟩
theorem signed_second (μ:Ω→ℝ) (F:Ω→J→Bool) (s:J→ℝ)
    (hs:∀ i,s i=1∨s i= -1)
    (hc:∀ i j,(∑ ω,μ ω*bitSign (F ω i)*bitSign (F ω j))=if i=j then 1 else 0):
    (∑ ω,μ ω*|∑ i,s i*bitSign (F ω i)|^2)=(Fintype.card J:ℝ) := by
  simp_rw [sq_abs]
  rw [pairwise_sum_second μ (fun ω i=>bitSign (F ω i)) s hc]
  have H (i:J):s i^2=1:=by rcases hs i with h|h <;> rw [h] <;> norm_num
  simp_rw [H,sum_const,card_univ,nsmul_eq_mul,mul_one]
theorem signed_entry (F:Ω→J→Bool) (s:J→ℝ) (hs:∀ i,s i=1∨s i= -1) (ω:Ω) (i:J):
    s i*bitSign (F ω i)=1∨s i*bitSign (F ω i)= -1 := by
  rcases hs i with h|h <;> cases F ω i <;> norm_num [h,bitSign]
/-- Operational pure-policy upper bound for every pairwise fair fact distribution. -/
theorem pairwise_tail_success_upper (μ:Ω→ℝ) (F:Ω→J→Bool)
    (r d:ℝ) (hn:0<Fintype.card J) (hr:0≤r) (hd:0<d)
    (mass:d+(Fintype.card J:ℝ)*r=1)
    (μs:∑ ω,μ ω=1) (μn:∀ ω,0≤μ ω)
    (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0)
    (hc:∀ i j,(∑ ω,μ ω*bitSign (F ω i)*bitSign (F ω j))=if i=j then 1 else 0)
    (e:J→Ω→Bool) (dec:J→Bool→Bool):
    dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec
      ≤(1+d+1/(4*(Fintype.card J:ℝ)*d))/2 := by
  let n:ℝ:=Fintype.card J
  have np:0<n:=by unfold n;exact_mod_cast hn
  obtain ⟨s,hs,H⟩:=pure_formula_dominance μ (fun _=>1/n) (symmetricQuery r d) F e dec μn fair
  rw [symmetric_envelope_slice μ F s hs r d hn] at H
  have B:=tail_law_bound μ (fun ω=>|∑ i,s i*bitSign (F ω i)|) n r d np hr hd mass μn μs
    (signed_second μ F s hs hc) (fun ω=>abs_nonneg _) (fun ω=>signed_abs_bound _ (signed_entry F s hs ω))
  rw [dispatch_success_corr μ _ _ F e dec μs (uniform_query_normalized hn) (symmetric_query_normalized r d mass)]
  linarith
/-- High-feedback rigidity: every pairwise fair law has exactly the direct noisy-query
value, even when its higher moments exhibit arbitrary dependence. -/
theorem pairwise_high_feedback (μ:Ω→ℝ) (F:Ω→J→Bool)
    (r d:ℝ) (hn:0<Fintype.card J) (hr:0≤r) (hd:0≤d)
    (mass:d+(Fintype.card J:ℝ)*r=1) (hq:1/2≤d+r)
    (μs:∑ ω,μ ω=1) (μn:∀ ω,0≤μ ω)
    (fair:∀ i,∑ ω,μ ω*bitSign (F ω i)=0)
    (hc:∀ i j,(∑ ω,μ ω*bitSign (F ω i)*bitSign (F ω j))=if i=j then 1 else 0):
    (∀ e dec,dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec≤(1+d+r)/2) ∧
    ∃ e dec,dispatchSuccess μ (fun _=>1/(Fintype.card J:ℝ)) (symmetricQuery r d) F e dec=(1+d+r)/2 := by
  let n:ℝ:=Fintype.card J
  have np:0<n:=by unfold n;exact_mod_cast hn
  have E (s:J→ℝ) (hs:∀ i,s i=1∨s i= -1) :
      dispatchEnvelope μ (fun _=>1/n) (symmetricQuery r d) F s=d+r := by
    rw [symmetric_envelope_slice μ F s hs r d hn]
    exact high_feedback_law μ (fun ω=>|∑ i,s i*bitSign (F ω i)|) n r d np hr hd mass hq
      (fun ω=>abs_nonneg _) (fun ω=>signed_abs_bound _ (signed_entry F s hs ω))
      (fun ω=>signed_gap _ (signed_entry F s hs ω)) μs (signed_second μ F s hs hc)
  constructor
  · intro e dec
    obtain ⟨s,hs,H⟩:=pure_formula_dominance μ (fun _=>1/n) (symmetricQuery r d) F e dec μn fair
    rw [E s hs] at H
    rw [dispatch_success_corr μ _ _ F e dec μs (uniform_query_normalized hn) (symmetric_query_normalized r d mass)]
    linarith
  · let s:J→ℝ:=fun _=>1
    have hs:∀ i,s i=1∨s i= -1:=fun _=>Or.inl rfl
    refine ⟨bestEncoder (fun _=>1/n) (symmetricQuery r d) F s,signDecoder s,?_⟩
    rw [dispatch_success_corr μ _ _ F _ _ μs (uniform_query_normalized hn) (symmetric_query_normalized r d mass),
      sign_formula_attained μ _ _ F s hs fair,E s hs]
    ring
#print axioms signed_gap
#print axioms signed_second
#print axioms pairwise_tail_success_upper
#print axioms pairwise_high_feedback
end
end DecisionDispatch
