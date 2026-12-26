import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import MathProofs.CorrelationGapFiniteLowMassCore

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

def weight (y : I → ℝ) (i : I) (b : Bool) : ℝ := if b then y i else 1-y i
def productLaw (y : I → ℝ) : Law I := fun S => ∏ i, weight y i (S i)
def exactPattern (A : Finset I) (b : Bool) (S : Bundle I) : ℝ :=
  if ∀ i∈A, S i=b then 1 else 0

theorem productLaw_nonneg (y : I → ℝ) (hy : ∀ i, 0≤y i ∧ y i≤1) :
    ∀ S,0≤productLaw y S := by
  intro S
  exact Finset.prod_nonneg fun i _ => by cases h : S i <;> simp [weight,h,(hy i).1,sub_nonneg.mpr (hy i).2]

theorem productLaw_factored (y : I → ℝ) (g : I → Bool → ℝ) :
    expect (productLaw y) (fun S => ∏ i, g i (S i)) =
      ∏ i, ∑ b : Bool, weight y i b * g i b := by
  unfold expect productLaw
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => weight y i b*g i b)).symm

theorem pattern_product (A : Finset I) (b : Bool) (S : Bundle I) :
    exactPattern A b S = ∏ i, (if i∈A then if S i=b then (1:ℝ) else 0 else 1) := by
  classical
  by_cases h : ∀ i∈A, S i=b
  · rw [exactPattern,if_pos h]
    symm
    exact Finset.prod_eq_one (fun i _ => by by_cases hi : i∈A <;> simp [hi,h i])
  · rw [exactPattern,if_neg h]
    push_neg at h
    obtain ⟨i,hi,hn⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hn])

theorem productLaw_pattern (y : I → ℝ) (A : Finset I) (b : Bool) :
    expect (productLaw y) (exactPattern A b) = ∏ i∈A, weight y i b := by
  rw [show exactPattern A b = (fun S => ∏ i, if i∈A then if S i=b then (1:ℝ) else 0 else 1) from funext (pattern_product A b)]
  rw [productLaw_factored y (fun i a => if i∈A then if a=b then 1 else 0 else 1)]
  calc
    _ = ∏ i, if i∈A then weight y i b else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈A
      · cases b <;> simp [Fintype.sum_bool,hi,weight]
      · simp [Fintype.sum_bool,hi,weight]
    _ = _ := by rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem productLaw_mass (y : I → ℝ) : ∑ S,productLaw y S = 1 := by
  rw [← expect_const_one]
  have e : exactPattern (∅ : Finset I) true = (fun _ : Bundle I => (1:ℝ)) := by
    funext S; simp [exactPattern]
  rw [← e,productLaw_pattern,Finset.prod_empty]

theorem productLaw_marginal (y : I → ℝ) (i : I) : marginal (productLaw y) i=y i := by
  have e : (fun S : Bundle I => bit (S i)) = exactPattern {i} true := by
    funext S; simp [bit,exactPattern]
  rw [marginal,e,productLaw_pattern,Finset.prod_singleton]
  simp [weight]

theorem productLaw_pair (y : I → ℝ) (i j : I) (hij : i≠j) :
    pairMoment (productLaw y) i j=y i*y j := by
  have e : (fun S : Bundle I => bit (S i && S j)) = exactPattern {i,j} true := by
    funext S
    cases hi:S i <;> cases hj:S j <;> simp [bit,exactPattern,hi,hj]
  rw [pairMoment,e,productLaw_pattern,Finset.prod_insert (by simpa using hij),Finset.prod_singleton]
  simp [weight]

theorem hit_add_noPattern (A : Finset I) (S : Bundle I) :
    hit A S + exactPattern A false S = 1 := by
  classical
  by_cases h : ∃ i∈A, S i=true
  · obtain ⟨i,hi,ht⟩ := h
    have hF : ¬∀ j∈A, S j=false := fun H => by have := H i hi; simp [ht] at this
    simp [hit_eq_one_of hi ht,exactPattern,hF]
  · have hF : ∀ i∈A, S i=false := by
      intro i hi
      cases hb:S i
      · rfl
      · exact (h ⟨i,hi,hb⟩).elim
    simp [hit,exactPattern,h,hF]

theorem productLaw_hit (y : I → ℝ) (A : Finset I) :
    expect (productLaw y) (hit A)=1-∏ i∈A,(1-y i) := by
  have e : expect (productLaw y) (fun S => hit A S + exactPattern A false S)=1 := by
    simp only [hit_add_noPattern,expect_const_one,productLaw_mass]
  have h : expect (productLaw y) (fun S => hit A S + exactPattern A false S) =
      expect (productLaw y) (hit A)+expect (productLaw y) (exactPattern A false) := by
    unfold expect
    simp only [mul_add,Finset.sum_add_distrib]
  rw [h,productLaw_pattern] at e
  simpa only [weight,Bool.false_eq_true,if_false] using eq_sub_of_add_eq e

#print axioms productLaw_pattern
#print axioms productLaw_marginal
#print axioms productLaw_pair
#print axioms productLaw_hit
end
end MathProofs.CorrelationGapFinite
