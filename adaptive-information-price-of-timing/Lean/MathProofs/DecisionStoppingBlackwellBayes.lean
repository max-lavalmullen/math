import MathProofs.DecisionStoppingBlackwellPrefix
namespace DecisionStoppingBlackwell
noncomputable section
open Finset
universe u
variable {S A C B:Type u} [Fintype S] [Fintype A] [Fintype B] [Fintype C] [Nonempty C]

def bayesRow (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ) (a:A) (c:C):ℝ:=∑ s,p s*P s a*U s c
def bayesRowMax (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ) (a:A):ℝ:=
  (univ.image (bayesRow p U P a)).max' (univ_nonempty.image _)
def bayesValue (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ):ℝ:=∑ a,bayesRowMax p U P a

theorem bayes_row_attained (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ) (a:A):
    ∃ c:C,bayesRow p U P a c=bayesRowMax p U P a:=by
  classical
  have H:=max'_mem (univ.image (bayesRow p U P a)) (univ_nonempty.image _)
  obtain ⟨c,_,E⟩:=mem_image.mp H
  exact ⟨c,E⟩
theorem bayes_row_le (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ) (a:A) (c:C):
    bayesRow p U P a c≤bayesRowMax p U P a:=by
  classical
  exact le_max' _ _ (mem_image_of_mem _ (mem_univ _))

theorem payoff_rows (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ) (K:A→C→ℝ):
    payoff p U (compose P K)=∑ a,∑ c,K a c*bayesRow p U P a c:=by
  unfold payoff compose bayesRow
  simp_rw [mul_sum,sum_mul]
  calc
    _ = ∑ s,∑ a,∑ c,p s*(P s a*K a c)*U s c:=by
      apply sum_congr rfl;intro s _
      rw [sum_comm]
    _ = ∑ a,∑ s,∑ c,p s*(P s a*K a c)*U s c:=sum_comm
    _ = _ :=by
      apply sum_congr rfl;intro a _
      rw [sum_comm]
      apply sum_congr rfl;intro c _
      apply sum_congr rfl;intro s _
      ring

theorem bayes_upper (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ) (K:A→C→ℝ) (KS:Stochastic K):
    payoff p U (compose P K)≤bayesValue p U P:=by
  rw [payoff_rows]
  apply sum_le_sum;intro a _
  calc
    _≤∑ c,K a c*bayesRowMax p U P a:=sum_le_sum fun c _=>mul_le_mul_of_nonneg_left (bayes_row_le p U P a c) (KS.1 a c)
    _=bayesRowMax p U P a:=by rw [←sum_mul,KS.2,one_mul]

theorem bayes_attained (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ):
    ∃ K:A→C→ℝ,Stochastic K ∧ payoff p U (compose P K)=bayesValue p U P:=by
  classical
  let pick (a:A):C:=(bayes_row_attained p U P a).choose
  have E(a:A):bayesRow p U P a (pick a)=bayesRowMax p U P a:=(bayes_row_attained p U P a).choose_spec
  refine ⟨fun a c=>if c=pick a then 1 else 0,⟨?_,?_⟩,?_⟩
  · intro a c;change 0 ≤ (if c=pick a then (1:ℝ) else 0);split_ifs <;> norm_num
  · intro a;simp
  · rw [payoff_rows]
    unfold bayesValue
    apply sum_congr rfl;intro a _
    simp [ite_mul,E]

theorem bayes_monotone (p:S→ℝ) (U:S→C→ℝ) (P:S→A→ℝ) (Q:S→B→ℝ)
    (D:Dominates P Q):bayesValue p U Q≤bayesValue p U P:=by
  obtain ⟨K,KS,E⟩:=bayes_attained p U Q
  obtain ⟨K',KS',E'⟩:=garbling_payoff D K KS p U
  rw [←E,←E']
  exact bayes_upper p U P K' KS'

/-- One coherent joint simultaneously minimizes every ordinary finite
Bayes decision value at every prefix. -/
theorem static_least_bayes {A L:ℕ→Type u} [∀ n,Fintype (A n)] [∀ n,Fintype (L n)]
    (P:∀ n,S→A n→ℝ) (J:∀ n,S→L n→ℝ)
    (PS:∀ n,Stochastic (P n)) (JS:∀ n,Stochastic (J n))
    (Z:Dominates (J 0) (P 0) ∧ Dominates (P 0) (J 0))
    (STEP:∀ n,PairJoin (J n) (P (n+1)) (J (n+1))):
    ∃ H:∀ n,S→History A n→ℝ,Coherent P H ∧ (∀ n,Stochastic (H n)) ∧
      (∀ K,Coherent P K→∀ n (p:S→ℝ) (U:S→C→ℝ),bayesValue p U (H n)≤bayesValue p U (K n)):=by
  obtain ⟨H,Coh,HS,Dom⟩:=coherent_global_least P J PS JS Z STEP
  exact ⟨H,Coh,HS,fun K KC n p U=>bayes_monotone p U (K n) (H n) (Dom K KC n)⟩

#print axioms bayes_upper
#print axioms bayes_attained
#print axioms bayes_monotone
#print axioms static_least_bayes
end
end DecisionStoppingBlackwell
