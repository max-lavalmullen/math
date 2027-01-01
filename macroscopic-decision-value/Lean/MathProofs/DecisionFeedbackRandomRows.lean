import Mathlib
namespace DecisionFeedback
open Finset
noncomputable section
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

def tableWeight (K : R→A→ℝ) (f:R→A) : ℝ := ∏ r,K r (f r)

theorem table_weight_nonneg (K : R→A→ℝ) (N : ∀ r a,0≤K r a) (f:R→A) :
    0≤tableWeight K f := by unfold tableWeight;exact prod_nonneg fun r _=>N r (f r)

theorem table_weight_sum_general (K : R→A→ℝ) :
    (∑ f:R→A,tableWeight K f)=∏ r,∑ a,K r a := by
  unfold tableWeight
  simpa only [Fintype.piFinset_univ] using (sum_prod_piFinset (univ:Finset A) K)

theorem table_weight_sum (K : R→A→ℝ) (S : ∀ r,∑ a,K r a=1) :
    (∑ f:R→A,tableWeight K f)=1 := by
  rw [table_weight_sum_general]
  simp_rw [S,prod_const_one]

theorem table_weight_marginal (K : R→A→ℝ) (S : ∀ r,∑ a,K r a=1) (r:R) (a:A) :
    (∑ f:R→A,if f r=a then tableWeight K f else 0)=K r a := by
  classical
  let L : R→A→ℝ:=fun i j=>if i=r ∧ j≠a then 0 else K i j
  have E (f:R→A) : (if f r=a then tableWeight K f else 0)=tableWeight L f := by
    by_cases h:f r=a
    · rw [if_pos h]
      unfold tableWeight
      apply prod_congr rfl
      intro i _
      dsimp [L]
      split_ifs with hz
      · obtain ⟨rfl,hz⟩:=hz
        exact False.elim (hz h)
      · rfl
    · rw [if_neg h]
      unfold tableWeight
      symm
      apply prod_eq_zero (mem_univ r)
      simp [L,h]
  simp_rw [E]
  rw [table_weight_sum_general,prod_eq_single r]
  · dsimp [L]
    simp only [true_and]
    rw [sum_eq_single a]
    · simp
    · intro b _ hb;simp [hb]
    · simp
  · intro i _ hi
    simp [L,hi,S i]
  · simp

theorem table_expect (K : R→A→ℝ) (S : ∀ r,∑ a,K r a=1) (r:R) (u:A→ℝ) :
    (∑ f:R→A,tableWeight K f*u (f r))=∑ a,K r a*u a := by
  classical
  calc
    _ = ∑ f:R→A,∑ a:A,(if f r=a then tableWeight K f else 0)*u a := by
      apply sum_congr rfl;intro f _
      rw [sum_eq_single (f r)]
      · simp
      · intro b _ hb;simp [Ne.symm hb]
      · simp
    _ = ∑ a:A,∑ f:R→A,(if f r=a then tableWeight K f else 0)*u a := sum_comm
    _ = _ := by simp_rw [←sum_mul,table_weight_marginal K S]

#print axioms table_weight_sum
#print axioms table_weight_marginal
#print axioms table_expect
end
end DecisionFeedback
