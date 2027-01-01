import MathProofs.DecisionDispatchParityOperational
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def subsetFacts : Finset J ≃ (J→Bool) where
  toFun:=fun S i=>decide (i∉S)
  invFun:=fun x=>univ.filter (fun i=>x i=false)
  left_inv:=by intro S;ext i;simp
  right_inv:=by intro x;funext i;cases h:x i <;> simp [h]
theorem subset_fact_magnitude (S:Finset J):
    factMagnitude (subsetFacts S)=|(Fintype.card J:ℝ)-2*(S.card:ℝ)| := by
  unfold factMagnitude
  congr 1
  have H (i:J):bitSign (subsetFacts S i)=1-2*(if i∈S then (1:ℝ) else 0):=by
    by_cases h:i∈S <;> norm_num [subsetFacts,bitSign,h]
  simp_rw [H,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←mul_sum]
  rw [sum_boole]
  have E:univ.filter (fun i=>i∈S)=S:=by ext i;simp
  rw [E]
theorem subset_fact_parity (S:Finset J):
    walsh univ (subsetFacts S)=(-1:ℝ)^S.card := by
  unfold walsh
  have H (i:J):bitSign (subsetFacts S i)=if i∈S then (-1:ℝ) else 1:=by
    by_cases h:i∈S <;> simp [subsetFacts,bitSign,h]
  simp_rw [H]
  rw [prod_ite]
  have E:univ.filter (fun i=>i∈S)=S:=by ext i;simp
  rw [E,prod_const,prod_const_one,mul_one]
theorem parity_coefficient_radial (g:ℝ→ℝ):
    walshCoeff (fun x:J→Bool=>g (factMagnitude x)) univ=
      (∑ j ∈ range (Fintype.card J+1), (Nat.choose (Fintype.card J) j:ℝ)*
        ((-1:ℝ)^j*g |(Fintype.card J:ℝ)-2*(j:ℝ)|)) /
      (2:ℝ)^Fintype.card J := by
  unfold walshCoeff
  rw [←Equiv.sum_comp (subsetFacts (J:=J)) (fun x=>g (factMagnitude x)*walsh univ x)]
  simp_rw [subset_fact_magnitude,subset_fact_parity]
  congr 1
  · rw [show (univ:Finset (Finset J))=(univ:Finset J).powerset by ext s;simp,sum_powerset]
    simp only [card_univ]
    apply sum_congr rfl;intro j _
    rw [sum_powersetCard _ _ (fun k=>g (|(Fintype.card J:ℝ)-2*(k:ℝ)|) * (-1:ℝ)^k)]
    simp [nsmul_eq_mul,mul_comm]
  · exact_mod_cast (show Fintype.card (J→Bool)=2^Fintype.card J by simp [Fintype.card_fun])
theorem parity_coefficient_binomial (r d:ℝ):
    walshCoeff (factScore (J:=J) r d) univ=
      (∑ j ∈ range (Fintype.card J+1), (Nat.choose (Fintype.card J) j:ℝ)*
        ((-1:ℝ)^j*sliceScore (Fintype.card J:ℝ) r d |(Fintype.card J:ℝ)-2*(j:ℝ)|)) /
      (2:ℝ)^Fintype.card J := by
  exact parity_coefficient_radial (J:=J) (sliceScore (Fintype.card J:ℝ) r d)
#print axioms parity_coefficient_radial
#print axioms subset_fact_magnitude
#print axioms subset_fact_parity
#print axioms parity_coefficient_binomial
end
end DecisionDispatch
