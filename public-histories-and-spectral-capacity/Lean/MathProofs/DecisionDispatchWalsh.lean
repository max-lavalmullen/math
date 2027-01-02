import MathProofs.DecisionDispatchBinaryFormula
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def walsh (S:Finset J) (x:J→Bool):ℝ:=∏ i ∈ S,bitSign (x i)
def walshCoeff (f:(J→Bool)→ℝ) (S:Finset J):ℝ:=
  (∑ x:J→Bool,f x*walsh S x)/(Fintype.card (J→Bool):ℝ)
theorem walsh_sign (S:Finset J) (x:J→Bool):walsh S x=1∨walsh S x= -1 := by
  unfold walsh
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    rcases ih with h|h <;> rw [h] <;> cases hx:x i <;> norm_num [hx,bitSign]
theorem walsh_square (S:Finset J) (x:J→Bool):walsh S x * walsh S x=1 := by
  rcases walsh_sign S x with h|h <;> norm_num [h]
theorem walsh_global_flip (S:Finset J) (x:J→Bool):
    walsh S (fun i=> !(x i))=(-1:ℝ)^S.card*walsh S x := by
  unfold walsh
  rw [←prod_const,←prod_mul_distrib]
  apply prod_congr rfl;intro i _
  cases h:x i <;> norm_num [h,bitSign]
def walshNeg : (J→Bool)≃(J→Bool) where
  toFun:=fun x i=> !(x i)
  invFun:=fun x i=> !(x i)
  left_inv:=by intro x;funext i;change Bool.not (Bool.not (x i))=x i; simp
  right_inv:=by intro x;funext i;change Bool.not (Bool.not (x i))=x i; simp
theorem odd_walsh_zero (f:(J→Bool)→ℝ) (S:Finset J)
    (even:∀ x,f (fun i=> !(x i))=f x) (odd:Odd S.card):
    walshCoeff f S=0 := by
  have H:=Equiv.sum_comp (walshNeg (J:=J)) (fun x=>f x*walsh S x)
  have E (x:J→Bool):f (walshNeg x)*walsh S (walshNeg x)= -(f x*walsh S x) := by
    change f (fun i=> !(x i))*walsh S (fun i=> !(x i))=_
    rw [even,walsh_global_flip,odd.neg_one_pow];ring
  simp_rw [E,sum_neg_distrib] at H
  unfold walshCoeff
  have Z:(∑ x:J→Bool,f x*walsh S x)=0:=by linarith
  rw [Z,zero_div]
theorem walsh_kernel (x y:J→Bool):
    (∑ S:Finset J,walsh S x*walsh S y)=
     if x=y then (Fintype.card (J→Bool):ℝ) else 0 := by
  classical
  unfold walsh
  simp_rw [←prod_mul_distrib]
  rw [show (univ:Finset (Finset J))=(univ:Finset J).powerset by ext s;simp,←prod_one_add]
  by_cases h:x=y
  · subst y
    rw [if_pos rfl]
    have E (i:J):1+bitSign (x i)*bitSign (x i)=(2:ℝ):=by cases h:x i <;> norm_num [h,bitSign]
    simp_rw [E]
    simp [Fintype.card_fun]
  · rw [if_neg h]
    obtain ⟨i,hi⟩:∃ i,x i≠y i:=by
      by_contra! H;exact h (funext H)
    apply prod_eq_zero (mem_univ i)
    cases hx:x i <;> cases hy:y i <;> simp_all [bitSign]
theorem walsh_expansion (f:(J→Bool)→ℝ) (x:J→Bool):
    (∑ S:Finset J,walshCoeff f S*walsh S x)=f x := by
  unfold walshCoeff
  simp_rw [div_mul_eq_mul_div,←sum_div]
  have P:0<(Fintype.card (J→Bool):ℝ):=by exact_mod_cast Fintype.card_pos (α:=J→Bool)
  apply (div_eq_iff P.ne').mpr
  calc
    _ = ∑ S:Finset J,∑ y:J→Bool,f y*(walsh S y*walsh S x):=by
      apply sum_congr rfl;intro S _
      rw [sum_mul];apply sum_congr rfl;intro y _;ring
    _ = ∑ y:J→Bool,∑ S:Finset J,f y*(walsh S y*walsh S x):=sum_comm
    _ = ∑ y:J→Bool,f y*(if y=x then (Fintype.card (J→Bool):ℝ) else 0):=by
      apply sum_congr rfl;intro y _
      rw [←mul_sum,walsh_kernel]
    _ = f x*(Fintype.card (J→Bool):ℝ):=by
      rw [sum_eq_single x]
      · simp
      · intro b _ hb;simp [hb]
      · simp
-- General expectation version: integrates the complete finite expansion over any
-- law of the latent state, allowing redundant latent labels.
theorem walsh_expect {Ω:Type} [Fintype Ω] (μ:Ω→ℝ) (F:Ω→J→Bool) (f:(J→Bool)→ℝ):
    (∑ ω,μ ω*f (F ω))=
      ∑ S:Finset J,walshCoeff f S*(∑ ω,μ ω*walsh S (F ω)) := by
  calc
    _ = ∑ ω,μ ω*(∑ S:Finset J,walshCoeff f S*walsh S (F ω)):=by
      apply sum_congr rfl;intro ω _;rw [walsh_expansion]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl;intro S _
      apply sum_congr rfl;intro ω _;ring
#print axioms walsh_sign
#print axioms walsh_global_flip
#print axioms odd_walsh_zero
#print axioms walsh_kernel
#print axioms walsh_expansion
#print axioms walsh_expect
end
end DecisionDispatch
