import MathProofs.DecisionDispatchWeightedWalkCutoff
import MathProofs.DecisionDispatchKrawtchoukScaled
import MathProofs.DecisionDispatchOperationalDecay
import MathProofs.DecisionDispatchParityLaw
namespace DecisionDispatch
open Finset Filter Topology
noncomputable section
def normalizedFact {n:ℕ} (x:Fin n→Bool):ℝ:=(∑ i,bitSign (x i))/Real.sqrt (n:ℝ)
def normalizedWalsh {n:ℕ} (j:ℕ) (x:Fin n→Bool):ℝ:=scaledWalsh j x/(Real.sqrt (n:ℝ))^j
theorem normalized_walsh_zero {n:ℕ} (x:Fin n→Bool):normalizedWalsh 0 x=1:=by
  simp [normalizedWalsh,scaled_walsh_zero]
theorem normalized_walsh_one {n:ℕ} (x:Fin n→Bool):normalizedWalsh 1 x=normalizedFact x:=by
  simp [normalizedWalsh,normalizedFact,scaled_walsh_one]
theorem normalized_walsh_outside {n:ℕ} (j:ℕ) (x:Fin n→Bool) (hj:n<j):
    normalizedWalsh j x=0:=by
  unfold normalizedWalsh scaledWalsh levelWalsh
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using hj)]
  simp
theorem normalized_walsh_recurrence {n:ℕ} (hn:0<n) (j:ℕ) (hj:j≤n) (x:Fin n→Bool):
    normalizedFact x*normalizedWalsh j x=normalizedWalsh (j+1) x+
      (if j=0 then 0 else normalizedKrawWeight n j*normalizedWalsh (j-1) x):=by
  cases j with
  | zero=>simp [normalized_walsh_zero,normalized_walsh_one]
  | succ j=>
    have N:0<(n:ℝ):=by exact_mod_cast hn
    have R:Real.sqrt (n:ℝ)≠0:=ne_of_gt (Real.sqrt_pos.2 N)
    have H:=scaled_walsh_recurrence j x (by simpa using (show j≤n by omega))
    simp only [Fintype.card_fin] at H
    unfold normalizedFact normalizedWalsh normalizedKrawWeight
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    rw [show (j+1+1:ℕ)=j+2 by omega]
    rw [H]
    field_simp [R,ne_of_gt N]
    have T:=Real.sq_sqrt N.le
    generalize Real.sqrt (n:ℝ)=t at *
    rw [←T]
    ring
theorem normalized_walsh_expect {n:ℕ} (j:ℕ):
    (∑ x:Fin n→Bool,uniformFacts x*normalizedWalsh j x)=if j=0 then 1 else 0:=by
  by_cases hz:j=0
  · subst j;simp [normalized_walsh_zero,uniform_facts_sum]
  · rw [if_neg hz]
    unfold normalizedWalsh scaledWalsh levelWalsh
    -- separate the fixed factorial and normalization from the finite sum
    calc
      _ = ∑ x:Fin n→Bool,∑ S∈(univ:Finset (Fin n)).powersetCard j,
          ((j.factorial:ℝ)*(Real.sqrt (n:ℝ)^j)⁻¹)*(uniformFacts x*walsh S x):=by
        apply sum_congr rfl;intro x _
        simp only [div_eq_mul_inv,←mul_sum,←sum_mul]
        ring
      _ = ((j.factorial:ℝ)*(Real.sqrt (n:ℝ)^j)⁻¹)*
          ∑ S∈(univ:Finset (Fin n)).powersetCard j, ∑ x:Fin n→Bool,uniformFacts x*walsh S x:=by
        rw [sum_comm,mul_sum]
        apply sum_congr rfl;intro S _
        rw [mul_sum]
      _=0:=by
        have H:∀ S∈(univ:Finset (Fin n)).powersetCard j,(∑ x:Fin n→Bool,uniformFacts x*walsh S x)=0:=by
          intro S hs
          apply walsh_uniform_zero
          have c: S.card=j:=(mem_powersetCard.mp hs).2
          exact card_pos.mp (by omega)
        rw [sum_eq_zero H,mul_zero]
#print axioms normalized_walsh_zero
#print axioms normalized_walsh_one
#print axioms normalized_walsh_outside
#print axioms normalized_walsh_recurrence
#print axioms normalized_walsh_expect
end
end DecisionDispatch
