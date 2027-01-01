import MathProofs.DecisionDispatchOddCertificate
import MathProofs.DecisionDispatchEvenReadout
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem subset_signed_sum (S:Finset J):
    (∑ i:J,bitSign (subsetFacts S i))=(Fintype.card J:ℝ)-2*(S.card:ℝ) := by
  have H (i:J):bitSign (subsetFacts S i)=1-2*(if i∈S then (1:ℝ) else 0):=by
    by_cases h:i∈S <;> norm_num [subsetFacts,bitSign,h]
  simp_rw [H,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←mul_sum]
  rw [sum_boole]
  have E:univ.filter (fun i=>i∈S)=S:=by ext i;simp
  rw [E]
theorem omit_sum_radial (g:ℝ→ℝ):
    (∑ j:J,walshCoeff (fun x:J→Bool=>g (factMagnitude x)) (omitSet j)) =
      (∑ j∈range (Fintype.card J+1),
        (Nat.choose (Fintype.card J) j:ℝ)*
        ((-1:ℝ)^j*((Fintype.card J:ℝ)-2*(j:ℝ))*g |(Fintype.card J:ℝ)-2*(j:ℝ)|)) /
      (2:ℝ)^Fintype.card J := by
  unfold walshCoeff
  rw [←sum_div,sum_comm]
  have E(x:J→Bool):(∑ j:J,g (factMagnitude x)*walsh (omitSet j) x)=
      g (factMagnitude x)*walsh univ x*(∑ j:J,bitSign (x j)):=by
    change (∑ j:J,g (factMagnitude x)*omitChar j x)=_
    simp_rw [omit_char_formula, mul_sum]
    apply sum_congr rfl;intro j _;ring
  simp_rw [E]
  rw [←Equiv.sum_comp (subsetFacts (J:=J)) (fun x=>g (factMagnitude x)*walsh univ x*(∑ j:J,bitSign (x j)))]
  simp_rw [subset_fact_parity,subset_signed_sum]
  simp_rw [subset_fact_magnitude]
  congr 1
  · rw [show (univ:Finset (Finset J))=(univ:Finset J).powerset by ext s;simp,sum_powerset]
    simp only [card_univ]
    apply sum_congr rfl;intro j _
    rw [sum_powersetCard _ _ (fun k=>g |(Fintype.card J:ℝ)-2*(k:ℝ)| * (-1:ℝ)^k * ((Fintype.card J:ℝ)-2*(k:ℝ)))]
    simp [nsmul_eq_mul]
    ring_nf <;> simp
  · exact_mod_cast (show Fintype.card (J→Bool)=2^Fintype.card J by simp [Fintype.card_fun])
theorem omit_coeff_sum_readout (r d:ℝ) (i:J):
    ((Fintype.card J:ℝ)*walshCoeff (factScore r d) (omitSet i)) =
      (∑ j∈range (Fintype.card J+1),
        (Nat.choose (Fintype.card J) j:ℝ)*
        ((-1:ℝ)^j*((Fintype.card J:ℝ)-2*(j:ℝ))*
          sliceScore (Fintype.card J:ℝ) r d |(Fintype.card J:ℝ)-2*(j:ℝ)|)) /
      (2:ℝ)^Fintype.card J := by
  have H:(∑ j:J,walshCoeff (factScore r d) (omitSet j))=
      (Fintype.card J:ℝ)*walshCoeff (factScore r d) (omitSet i):=by
    simp_rw [omit_coeff_symmetric r d _ i,sum_const,card_univ,nsmul_eq_mul]
  rw [←H]
  exact omit_sum_radial (J:=J) (sliceScore (Fintype.card J:ℝ) r d)
#print axioms omit_sum_radial
#print axioms subset_signed_sum
#print axioms omit_coeff_sum_readout
end
end DecisionDispatch
