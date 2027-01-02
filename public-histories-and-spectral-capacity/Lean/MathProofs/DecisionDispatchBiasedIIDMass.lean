import MathProofs.DecisionDispatchBiasedMarginals
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def biasedIIDMass (p:ℝ) (x:J→Bool):ℝ:=∏ i:J,bernProb p (x i)
theorem biased_iid_mass_nonneg (p:ℝ) (hp:0≤p) (hp1:p≤1) (x:J→Bool):0≤biasedIIDMass p x:=by
  apply prod_nonneg;intro i _
  cases h:x i <;> simp [bernProb,h] <;> linarith
theorem biased_iid_mass_sum (p:ℝ):(∑ x:J→Bool,biasedIIDMass p x)=1:=by
  unfold biasedIIDMass
  rw [←Fintype.piFinset_univ, sum_prod_piFinset]
  simp [Fintype.sum_bool,bernProb]
theorem biased_iid_centered_moment (p:ℝ) (S:Finset J) (hn:S.Nonempty):
    ∑ x:J→Bool,biasedIIDMass p x*centeredProduct p S x=0:=by
  let g(i:J)(b:Bool):ℝ:=bernProb p b*(if i∈S then centeredBit p b else 1)
  have E(x:J→Bool):biasedIIDMass p x*centeredProduct p S x=∏ i:J,g i (x i):=by
    unfold biasedIIDMass centeredProduct g
    rw [prod_mul_distrib,←prod_filter]
    congr 1
    simp
  simp_rw [E]
  rw [←Fintype.piFinset_univ,sum_prod_piFinset]
  obtain ⟨i,hi⟩:=hn
  apply prod_eq_zero (mem_univ i)
  simp [g,hi,Fintype.sum_bool,bernProb,centeredBit,bernBit]
  ring
theorem biased_iid_moments (p:ℝ) (k:ℕ):biasedMoments p (biasedIIDMass (J:=J) p) id k:=by
  intro S hn _
  exact biased_iid_centered_moment p S hn
#print axioms biased_iid_mass_nonneg
#print axioms biased_iid_mass_sum
#print axioms biased_iid_centered_moment
#print axioms biased_iid_moments
end
end DecisionDispatch
