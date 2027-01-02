import MathProofs.DecisionDispatchParity
import MathProofs.DecisionDispatchIIDBinary
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem walsh_uniform_zero (S:Finset J) (hS:S.Nonempty):
    (∑ x:J→Bool,uniformFacts x*walsh S x)=0 := by
  obtain ⟨i,hi⟩:=hS
  let f (x:J→Bool):ℝ:=uniformFacts x*walsh S x
  have H:=Equiv.sum_comp (flipCoordinate i) f
  have E (x:J→Bool):f (flipCoordinate i x)= -f x := by
    unfold f walsh uniformFacts
    rw [←insert_erase hi,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _)]
    rw [flip_coordinate_apply,if_pos rfl,bit_sign_not]
    have Z:(∏ j ∈ S.erase i, bitSign (flipCoordinate i x j))=∏ j ∈ S.erase i,bitSign (x j):=by
      apply prod_congr rfl;intro j hj
      rw [flip_coordinate_apply,if_neg (ne_of_mem_erase hj)]
    rw [Z];ring
  simp_rw [E,sum_neg_distrib] at H
  change - (∑ x:J→Bool,f x)=∑ x:J→Bool,f x at H
  change (∑ x:J→Bool,f x)=0
  linarith
theorem walsh_complement_product (S:Finset J) (x:J→Bool):
    walsh S x*walsh univ x=walsh Sᶜ x := by
  have H:walsh S x*walsh Sᶜ x=walsh univ x:=prod_mul_prod_compl S (fun i=>bitSign (x i))
  rw [←H,←mul_assoc,walsh_square,one_mul]
def parityLaw (c:ℝ) (x:J→Bool):ℝ:=uniformFacts x*(1+c*walsh univ x)
theorem parity_law_nonneg (c:ℝ) (hc:|c|≤1) (x:J→Bool):0≤parityLaw c x := by
  unfold parityLaw
  apply mul_nonneg (by unfold uniformFacts;positivity)
  rcases walsh_sign univ x with h|h <;> rw [h] <;> linarith [le_abs_self c,neg_le_abs c]
theorem parity_law_mass (c:ℝ) (hn:0<Fintype.card J):
    (∑ x:J→Bool,parityLaw c x)=1 := by
  have H:(univ:Finset J).Nonempty:=by exact univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn)
  unfold parityLaw
  calc
    _ = ∑ x:J→Bool,(uniformFacts x+c*(uniformFacts x*walsh univ x)):=by
      apply sum_congr rfl;intro x _;ring
    _ =1:=by rw [sum_add_distrib,←mul_sum,uniform_facts_sum,walsh_uniform_zero univ H];ring
theorem parity_law_proper_moment (c:ℝ) (S:Finset J) (hS:S.Nonempty) (hU:S≠univ):
    (∑ x:J→Bool,parityLaw c x*walsh S x)=0 := by
  have C:Sᶜ.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h;apply hU
    simpa using congrArg (fun t:Finset J=>tᶜ) h
  unfold parityLaw
  calc
    _=∑ x:J→Bool,(uniformFacts x*walsh S x+c*(uniformFacts x*walsh Sᶜ x)):=by
      apply sum_congr rfl;intro x _
      rw [←walsh_complement_product];ring
    _=0:=by rw [sum_add_distrib,←mul_sum,walsh_uniform_zero S hS,walsh_uniform_zero Sᶜ C];ring
theorem parity_law_payoff (c:ℝ) (f:(J→Bool)→ℝ):
    (∑ x:J→Bool,parityLaw c x*f x)=walshCoeff f ∅+c*walshCoeff f univ := by
  unfold parityLaw uniformFacts walshCoeff
  simp only [walsh,prod_empty,mul_one]
  -- distribute the common normalization across the entire finite sum.
  calc
    _ = ∑ x:J→Bool, (f x/(Fintype.card (J→Bool):ℝ)+c*(f x*(∏ i,bitSign (x i))/(Fintype.card (J→Bool):ℝ))) := by
      apply sum_congr rfl;intro x _;ring
    _ = _ := by rw [sum_add_distrib,←mul_sum,←sum_div,←sum_div]
theorem parity_law_attains (f:(J→Bool)→ℝ):
    ∃ c:ℝ, |c|≤1∧(∑ x:J→Bool,parityLaw c x*f x)=walshCoeff f ∅+|walshCoeff f univ| := by
  by_cases h:0≤walshCoeff f univ
  · refine ⟨1,by norm_num,?_⟩
    rw [parity_law_payoff,one_mul,abs_of_nonneg h]
  · refine ⟨-1,by norm_num,?_⟩
    rw [parity_law_payoff,neg_one_mul,abs_of_nonpos (le_of_not_ge h)]
#print axioms walsh_uniform_zero
#print axioms walsh_complement_product
#print axioms parity_law_nonneg
#print axioms parity_law_mass
#print axioms parity_law_proper_moment
#print axioms parity_law_payoff
#print axioms parity_law_attains
end
end DecisionDispatch
