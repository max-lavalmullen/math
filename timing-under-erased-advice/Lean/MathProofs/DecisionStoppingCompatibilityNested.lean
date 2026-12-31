import MathProofs.DecisionStoppingCompatibilityErasureLaw
import MathProofs.DecisionStoppingTimingHorizonErasureLaw
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset DecisionStoppingTiming.Horizon
variable {S:Type} [Fintype S] [Nonempty S] [DecidableEq S]

def multiNestedSignal (m k:ℕ) (x:S×Fin (m+1)):Option S:=if x.2.val≤k then some x.1 else none
def multiNestedMass (r:ℕ→ℝ) (m:ℕ) (x:S×Fin (m+1)):ℝ:=revealTimeMass r x.2.val/(Fintype.card S:ℝ)

theorem multi_nested_nonneg (r:ℕ→ℝ) (m:ℕ) (R:0≤r 0) (MON:Monotone r) (x:S×Fin (m+1)):
    0 ≤ multiNestedMass r m x:=div_nonneg (revealTimeMass_nonneg r R MON x.2.val) (by positivity)

theorem multi_nested_total (r:ℕ→ℝ) (m:ℕ) (R:r m=1):
    (∑ x:S×Fin (m+1),multiNestedMass r m x)=1:=by
  rw [Fintype.sum_prod_type]
  simp [multiNestedMass,←sum_div,nested_rank_total,R]

theorem multi_nested_joint (r:ℕ→ℝ) (m:ℕ) (R:r m=1) (Constant:∀ k,r (min k m)=r k):
    MultiErasureJoint r (multiNestedMass (S:=S) r m) (multiNestedSignal m) (fun x=>x.1):=by
  intro k s v
  rw [Fintype.sum_prod_type]
  have E (x:S) (y:Fin (m+1)):
    (if x=s ∧ multiNestedSignal m k (x,y)=v then multiNestedMass r m (x,y) else 0)=
    (if x=s then (if multiNestedSignal m k (x,y)=v then multiNestedMass r m (x,y) else 0) else 0):=by
      by_cases H:x=s <;> simp [H]
  simp_rw [E]
  rw [show (∑ x:S,∑ y:Fin (m+1),if x=s then (if multiNestedSignal m k (x,y)=v then multiNestedMass r m (x,y) else 0) else 0)=
      ∑ y:Fin (m+1),if multiNestedSignal m k (s,y)=v then multiNestedMass r m (s,y) else 0 from by
      rw [sum_comm];apply sum_congr rfl;intro y _;simp]
  have A:(∑ y:Fin (m+1),if y.val≤k then revealTimeMass r y.val/(Fintype.card S:ℝ) else 0)=r k/(Fintype.card S:ℝ):=by
    rw [←Constant k,←nested_rank_sum r m k,sum_div]
    apply sum_congr rfl;intro y _;split_ifs <;> simp
  have Tot:(∑ y:Fin (m+1),revealTimeMass r y.val/(Fintype.card S:ℝ))=1/(Fintype.card S:ℝ):=by
    rw [←sum_div,nested_rank_total,R]
  have B:(∑ y:Fin (m+1),if y.val≤k then 0 else revealTimeMass r y.val/(Fintype.card S:ℝ))=(1-r k)/(Fintype.card S:ℝ):=by
    have Q:(∑ y:Fin (m+1),if y.val≤k then revealTimeMass r y.val/(Fintype.card S:ℝ) else 0)+
        (∑ y:Fin (m+1),if y.val≤k then 0 else revealTimeMass r y.val/(Fintype.card S:ℝ))=1/(Fintype.card S:ℝ):=by
      rw [←sum_add_distrib,←Tot];apply sum_congr rfl;intro y _;split_ifs <;> ring
    rw [sub_div]
    linarith
  cases v with
  | none=>
    change _=(1-r k)/(Fintype.card S:ℝ)
    rw [←B]
    apply sum_congr rfl;intro y _
    unfold multiNestedSignal multiNestedMass
    by_cases H:y.val≤k <;> simp [H]
  | some t=>
    by_cases H:s=t
    · simp only [erasureChannel,H,if_true]
      rw [←A]
      apply sum_congr rfl;intro y _
      unfold multiNestedSignal multiNestedMass
      by_cases K:y.val≤k <;> simp [K,H]
    · simp [erasureChannel,H]
      apply sum_eq_zero;intro y _
      unfold multiNestedSignal
      by_cases K:y.val≤k <;> simp [K,H]

/-- Every full history of a nested erasure experiment contains no more
information than its last signal: for erased histories all earlier signals
are erased, and otherwise the true state has already been disclosed. -/
theorem nested_erased_history (m k:ℕ) (x:S×Fin (m+1)) (H:multiNestedSignal m k x=none):
    ∀ i≤k,multiNestedSignal m i x=none:=by
  intro i hi
  have N:¬x.2.val≤k:=by
    intro Q; simp [multiNestedSignal,Q] at H
  simp [multiNestedSignal,show ¬ (x.2.val ≤ i) from fun q=>N (q.trans hi)]

/-- Exact fixed-date success upper bound, including any randomized
history-based rule (represented by state action probabilities). -/
theorem nested_prefix_accuracy_upper (r:ℕ→ℝ) (m k:ℕ) (R:r m=1) (Constant:∀ k,r (min k m)=r k)
    (R0:0≤r 0) (RM:Monotone r)
    (prob:(S×Fin (m+1))→S→ℝ) (PN:∀ x s,0≤prob x s)
    (PT:∀ x,∑ s,prob x s=1)
    (NA:∀ x y,(∀ i≤k,multiNestedSignal m i x=multiNestedSignal m i y)→prob x=prob y):
    (∑ x:S×Fin (m+1),multiNestedMass r m x*prob x x.1)≤r k+(1-r k)/(Fintype.card S:ℝ):=by
  classical
  have U(x:S×Fin (m+1))(s:S):prob x s≤1:=by
    rw [←PT x];exact single_le_sum (fun t _=>PN x t) (mem_univ s)
  rw [Fintype.sum_prod_type,sum_comm]
  have B (j:Fin (m+1)):(∑ s:S,multiNestedMass r m (s,j)*prob (s,j) s)≤
      if j.val≤k then revealTimeMass r j.val else revealTimeMass r j.val/(Fintype.card S:ℝ):=by
    have NN:0≤revealTimeMass r j.val/(Fintype.card S:ℝ):=div_nonneg (revealTimeMass_nonneg r R0 RM j.val) (by positivity)
    by_cases K:j.val≤k
    · rw [if_pos K]
      calc
        _ ≤ ∑ s:S,revealTimeMass r j.val/(Fintype.card S:ℝ)*1:=by
          apply sum_le_sum;intro s _;exact mul_le_mul_of_nonneg_left (U _ _) NN
        _ = _ :=by simp;field_simp
    · rw [if_neg K]
      let s0:S:=Classical.choice inferInstance
      have H(s:S):prob (s,j)=prob (s0,j):=by
        apply NA
        intro i hi
        have E:¬ (j.val ≤ i) :=fun q=>K (q.trans hi)
        simp [multiNestedSignal,E]
      simp only [multiNestedMass,H,←mul_sum,PT,mul_one,le_refl]
  apply (sum_le_sum fun j _=>B j).trans_eq
  have E:(∑ j:Fin (m+1),if j.val≤k then revealTimeMass r j.val else revealTimeMass r j.val/(Fintype.card S:ℝ))=
      (∑ j:Fin (m+1),if j.val≤k then revealTimeMass r j.val else 0)+
      (∑ j:Fin (m+1),if j.val≤k then 0 else revealTimeMass r j.val)/(Fintype.card S:ℝ):=by
    rw [sum_div,←sum_add_distrib];apply sum_congr rfl;intro j _;split_ifs <;> simp
  have F:(∑ j:Fin (m+1),if j.val≤k then 0 else revealTimeMass r j.val)=1-r k:=by
    have T:(∑ j:Fin (m+1),if j.val≤k then revealTimeMass r j.val else 0)+
        (∑ j:Fin (m+1),if j.val≤k then 0 else revealTimeMass r j.val)=1:=by
      rw [←sum_add_distrib,←R,←nested_rank_total r m];apply sum_congr rfl;intro j _;split_ifs <;> simp
    rw [nested_rank_sum,Constant] at T
    linarith
  rw [E,nested_rank_sum,Constant,F]

#print axioms multi_nested_joint
#print axioms multi_nested_total
#print axioms nested_prefix_accuracy_upper
end
end DecisionStoppingGeneralPayoff
