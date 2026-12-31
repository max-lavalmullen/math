import MathProofs.DecisionStoppingPriorErasureLaw
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {S A:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A]
def priorNestedMass (prior:S→ℝ) (r:ℕ→ℝ) (m:ℕ) (x:S×Fin (m+1)):ℝ:=prior x.1*revealTimeMass r x.2.val

theorem prior_nested_nonneg (prior:S→ℝ) (r:ℕ→ℝ) (m:ℕ) (PN:∀ s,0≤prior s) (R:0≤r 0) (MON:Monotone r) (x:S×Fin (m+1)):
    0 ≤ priorNestedMass prior r m x:=mul_nonneg (PN x.1) (revealTimeMass_nonneg r R MON x.2.val)

theorem prior_nested_total (prior:S→ℝ) (PT:∑ s,prior s=1) (r:ℕ→ℝ) (m:ℕ) (R:r m=1):
    (∑ x:S×Fin (m+1),priorNestedMass prior r m x)=1:=by
  rw [Fintype.sum_prod_type]
  simp [priorNestedMass,←mul_sum,nested_rank_total,R,PT]

theorem prior_nested_joint (prior:S→ℝ) (r:ℕ→ℝ) (m:ℕ) (R:r m=1) (Constant:∀ k,r (min k m)=r k):
    PriorErasureJoint prior r (priorNestedMass prior r m) (multiNestedSignal m) (fun x=>x.1):=by
  intro k s v
  rw [Fintype.sum_prod_type]
  have E (x:S) (y:Fin (m+1)):
    (if x=s ∧ multiNestedSignal m k (x,y)=v then priorNestedMass prior r m (x,y) else 0)=
    (if x=s then (if multiNestedSignal m k (x,y)=v then priorNestedMass prior r m (x,y) else 0) else 0):=by
      by_cases H:x=s <;> simp [H]
  simp_rw [E]
  rw [show (∑ x:S,∑ y:Fin (m+1),if x=s then (if multiNestedSignal m k (x,y)=v then priorNestedMass prior r m (x,y) else 0) else 0)=
      ∑ y:Fin (m+1),if multiNestedSignal m k (s,y)=v then priorNestedMass prior r m (s,y) else 0 from by
      rw [sum_comm];apply sum_congr rfl;intro y _;simp]
  have A:(∑ y:Fin (m+1),if y.val≤k then prior s*revealTimeMass r y.val else 0)=prior s*r k:=by
    rw [←Constant k,←nested_rank_sum r m k,mul_sum]
    apply sum_congr rfl;intro y _;split_ifs <;> simp
  have Tot:(∑ y:Fin (m+1),prior s*revealTimeMass r y.val)=prior s:=by
    rw [←mul_sum,nested_rank_total,R,mul_one]
  have B:(∑ y:Fin (m+1),if y.val≤k then 0 else prior s*revealTimeMass r y.val)=prior s*(1-r k):=by
    have Q:(∑ y:Fin (m+1),if y.val≤k then prior s*revealTimeMass r y.val else 0)+
        (∑ y:Fin (m+1),if y.val≤k then 0 else prior s*revealTimeMass r y.val)=prior s:=by
      rw [←sum_add_distrib]; apply Eq.trans _ Tot; apply sum_congr rfl;intro y _;split_ifs <;> ring
    rw [mul_sub,mul_one]
    linarith
  cases v with
  | none=>
    change _=prior s*(1-r k)
    rw [←B]
    apply sum_congr rfl;intro y _
    unfold multiNestedSignal priorNestedMass
    by_cases H:y.val≤k <;> simp [H]
  | some t=>
    by_cases H:s=t
    · subst t
      simp only [erasureChannel,if_true]
      rw [←A]
      apply sum_congr rfl;intro y _
      unfold multiNestedSignal priorNestedMass
      by_cases K:y.val≤k <;> simp [K]
    · simp [erasureChannel,H]
      apply sum_eq_zero;intro y _
      unfold multiNestedSignal
      by_cases K:y.val≤k <;> simp [K,H]


/-- Exact upper bound on any precommitted date with the least-favourable
nested coupling; arbitrary finite payoff and prior. -/
theorem prior_nested_payoff_upper (prior:S→ℝ) (PN:∀ s,0≤prior s)
    (r:ℕ→ℝ) (m k:ℕ) (R:r m=1) (Constant:∀ k,r (min k m)=r k)
    (R0:0≤r 0) (RM:Monotone r)
    (u:S→A→ℝ) (M:S→ℝ) (L:ℝ)
    (U:∀ s a,u s a≤M s) (BL:∀ a,∑ s,prior s*u s a≤(∑ s,prior s*M s)-L)
    (prob:(S×Fin (m+1))→A→ℝ) (WN:∀ x a,0≤prob x a) (WT:∀ x,∑ a,prob x a=1)
    (NA:∀ x y,(∀ i≤k,multiNestedSignal m i x=multiNestedSignal m i y)→prob x=prob y):
    (∑ x:S×Fin (m+1),priorNestedMass prior r m x*(∑ a,prob x a*u x.1 a))≤
      (∑ s,prior s*M s)-L*(1-r k):=by
  classical
  let F:=∑ s,prior s*M s
  have B (j:Fin (m+1)):(∑ s:S,priorNestedMass prior r m (s,j)*(∑ a,prob (s,j) a*u s a))≤
      revealTimeMass r j.val*(if j.val≤k then F else F-L):=by
    have NN:=revealTimeMass_nonneg r R0 RM j.val
    have E:(∑ s:S,priorNestedMass prior r m (s,j)*(∑ a,prob (s,j) a*u s a))=
      revealTimeMass r j.val*(∑ s,prior s*(∑ a,prob (s,j) a*u s a)):=by
      rw [mul_sum];apply sum_congr rfl;intro s _;simp [priorNestedMass];ring
    rw [E]
    apply mul_le_mul_of_nonneg_left _ NN
    by_cases K:j.val≤k
    · rw [if_pos K]
      apply sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ (PN s)
      calc
        (∑ a,prob (s,j) a*u s a)≤∑ a,prob (s,j) a*M s :=
          sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (U s a) (WN _ _)
        _=M s:=by rw [←sum_mul,WT,one_mul]
    · rw [if_neg K]
      let s0:S:=Classical.choice inferInstance
      have H(s:S):prob (s,j)=prob (s0,j):=by
        apply NA
        intro i hi
        have E:¬ (j.val ≤ i):=fun q=>K (q.trans hi)
        simp [multiNestedSignal,E]
      simp_rw [H,mul_sum]
      rw [sum_comm]
      calc
        (∑ a,∑ s,prior s*(prob (s0,j) a*u s a))=
          ∑ a,prob (s0,j) a*(∑ s,prior s*u s a):=by
          apply sum_congr rfl;intro a _;rw [mul_sum];apply sum_congr rfl;intro s _;ring
        _≤∑ a,prob (s0,j) a*(F-L):=sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (BL a) (WN _ _)
        _=F-L:=by rw [←sum_mul,WT,one_mul]
  rw [Fintype.sum_prod_type,sum_comm]
  apply (sum_le_sum fun j _=>B j).trans_eq
  have E (j:Fin (m+1)):revealTimeMass r j.val*(if j.val≤k then F else F-L)=
    revealTimeMass r j.val*(F-L)+(if j.val≤k then revealTimeMass r j.val else 0)*L:=by
    split_ifs <;> ring
  simp_rw [E,sum_add_distrib,←sum_mul,nested_rank_total,R,one_mul,nested_rank_sum,Constant]
  unfold F;ring
#print axioms prior_nested_nonneg
#print axioms prior_nested_total
#print axioms prior_nested_joint
#print axioms prior_nested_payoff_upper
end
end DecisionStoppingGeneralPayoff
