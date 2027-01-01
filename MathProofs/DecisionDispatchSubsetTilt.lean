import MathProofs.DecisionDispatchWalsh
import MathProofs.DecisionDispatchIIDBinary
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem walsh_coordinate_flip_in (S:Finset J) (i:J) (hi:i∈S) (x:J→Bool):
    walsh S (flipCoordinate i x)= -walsh S x := by
  unfold walsh
  rw [←insert_erase hi,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _)]
  rw [flip_coordinate_apply,if_pos rfl,bit_sign_not]
  have E:(∏ j ∈ S.erase i,bitSign (flipCoordinate i x j))=∏ j ∈ S.erase i,bitSign (x j):=by
    apply prod_congr rfl;intro j hj
    rw [flip_coordinate_apply,if_neg (ne_of_mem_erase hj)]
  rw [E];ring
theorem walsh_coordinate_flip_out (S:Finset J) (i:J) (hi:i∉S) (x:J→Bool):
    walsh S (flipCoordinate i x)=walsh S x := by
  unfold walsh
  apply prod_congr rfl;intro j hj
  have h:j≠i:=by intro e;subst j;exact hi hj
  rw [flip_coordinate_apply,if_neg h]
theorem walsh_cross_zero (S T:Finset J) (h:S≠T):
    (∑ x:J→Bool,uniformFacts x*walsh S x*walsh T x)=0 := by
  classical
  have W:∃ i,(i∈S∧i∉T)∨(i∈T∧i∉S):=by
    by_contra! A
    apply h;ext i
    specialize A i
    tauto
  obtain ⟨i,hi|hi⟩:=W
  all_goals
    let f (x:J→Bool):ℝ:=uniformFacts x*walsh S x*walsh T x
    have H:=Equiv.sum_comp (flipCoordinate i) f
    have E (x:J→Bool):f (flipCoordinate i x)= -f x := by
      unfold f uniformFacts
      first
      | rw [walsh_coordinate_flip_in S i hi.1,walsh_coordinate_flip_out T i hi.2];ring
      | rw [walsh_coordinate_flip_out S i hi.2,walsh_coordinate_flip_in T i hi.1];ring
    simp_rw [E,sum_neg_distrib] at H
    change - (∑ x:J→Bool,f x)=∑ x:J→Bool,f x at H
    change (∑ x:J→Bool,f x)=0
    linarith
theorem walsh_uniform_orthogonal (S T:Finset J):
    (∑ x:J→Bool,uniformFacts x*walsh S x*walsh T x)=if S=T then 1 else 0 := by
  by_cases h:S=T
  · subst T;rw [if_pos rfl]
    have E(x:J→Bool):uniformFacts x*walsh S x*walsh S x=uniformFacts x:=by rw [mul_assoc,walsh_square,mul_one]
    simp_rw [E];exact uniform_facts_sum
  · rw [if_neg h];exact walsh_cross_zero S T h
def subsetTilt (S:Finset J) (c:ℝ) (x:J→Bool):ℝ:=uniformFacts x*(1+c*walsh S x)
theorem subset_tilt_nonneg (S:Finset J) (c:ℝ) (hc:|c|≤1) (x:J→Bool):0≤subsetTilt S c x := by
  unfold subsetTilt
  apply mul_nonneg (by unfold uniformFacts;positivity)
  rcases walsh_sign S x with h|h <;> rw [h] <;> linarith [le_abs_self c,neg_le_abs c]
theorem subset_tilt_moment (S T:Finset J) (c:ℝ):
    (∑ x:J→Bool,subsetTilt S c x*walsh T x)=(if T=∅ then 1 else 0)+c*(if S=T then 1 else 0) := by
  unfold subsetTilt
  calc
    _ = ∑ x:J→Bool,(uniformFacts x*walsh T x+c*(uniformFacts x*walsh S x*walsh T x)):=by
      apply sum_congr rfl;intro x _;ring
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,walsh_uniform_orthogonal]
      have H:=walsh_uniform_orthogonal T (∅:Finset J)
      simp only [walsh,prod_empty,mul_one] at H
      change (∑ x:J→Bool,uniformFacts x*walsh T x)=(if T=∅ then 1 else 0) at H
      rw [H]
theorem subset_tilt_mass (S:Finset J) (c:ℝ) (hS:S.Nonempty):
    (∑ x:J→Bool,subsetTilt S c x)=1 := by
  have H:=subset_tilt_moment S ∅ c
  simpa [walsh,Finset.nonempty_iff_ne_empty.mp hS] using H
theorem subset_tilt_payoff (S:Finset J) (c:ℝ) (f:(J→Bool)→ℝ):
    (∑ x:J→Bool,subsetTilt S c x*f x)=walshCoeff f ∅+c*walshCoeff f S := by
  unfold subsetTilt uniformFacts walshCoeff
  simp only [walsh,prod_empty,mul_one]
  calc
    _ = ∑ x:J→Bool,(f x/(Fintype.card (J→Bool):ℝ)+c*(f x*(∏ i ∈ S,bitSign (x i))/(Fintype.card (J→Bool):ℝ))) := by
      apply sum_congr rfl;intro x _;ring
    _ = _ := by rw [sum_add_distrib,←mul_sum,←sum_div,←sum_div]
/-- Independent lower witness via a single higher-order Fourier coefficient.
All nonempty moments on sets of size at most k vanish if k<|S|. -/
theorem subset_tilt_witness (S:Finset J) (k:ℕ) (h:k<S.card) (f:(J→Bool)→ℝ):
    ∃ μ:(J→Bool)→ℝ,(∀ x,0≤μ x)∧(∑ x,μ x)=1∧
      (∀ T:Finset J,T.Nonempty→T.card≤k→∑ x,μ x*walsh T x=0)∧
      (∑ x,μ x*f x)=walshCoeff f ∅+|walshCoeff f S| := by
  let c:ℝ:=if 0≤walshCoeff f S then 1 else -1
  have hc:|c|≤1:=by unfold c;split <;> norm_num
  have sn:S.Nonempty:=card_pos.mp (by omega)
  refine ⟨subsetTilt S c,subset_tilt_nonneg S c hc,subset_tilt_mass S c sn,?_,?_⟩
  · intro T hn ht
    rw [subset_tilt_moment,if_neg (nonempty_iff_ne_empty.mp hn),if_neg (show S≠T by intro e;subst T;omega)]
    ring
  · rw [subset_tilt_payoff]
    unfold c;split
    · rw [one_mul,abs_of_nonneg (by assumption)]
    · rw [neg_one_mul,abs_of_nonpos (le_of_not_ge (by assumption))]
#print axioms walsh_coordinate_flip_in
#print axioms walsh_coordinate_flip_out
#print axioms walsh_cross_zero
#print axioms walsh_uniform_orthogonal
#print axioms subset_tilt_nonneg
#print axioms subset_tilt_moment
#print axioms subset_tilt_mass
#print axioms subset_tilt_payoff
#print axioms subset_tilt_witness
end
end DecisionDispatch
