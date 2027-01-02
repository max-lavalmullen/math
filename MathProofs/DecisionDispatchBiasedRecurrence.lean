import MathProofs.DecisionDispatchBiasedMarginals
import MathProofs.DecisionDispatchKrawtchoukRecurrence
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def centeredLevel (p:ℝ) (s:ℕ) (x:J→Bool):ℝ:=∑ S∈(univ:Finset J).powersetCard s,centeredProduct p S x
theorem centered_level_zero (p:ℝ) (x:J→Bool):centeredLevel p 0 x=1:=by simp [centeredLevel,centeredProduct]
theorem centered_level_one (p:ℝ) (x:J→Bool):centeredLevel p 1 x=∑ i:J,centeredBit p (x i):=by
  unfold centeredLevel
  rw [powersetCard_one,sum_map]
  simp [centeredProduct]
theorem centered_out_pair_insertion (p:ℝ) (s:ℕ) (x:J→Bool):
    (∑ a∈outPairs s,centeredBit p (x a.2)*centeredProduct p a.1 x)=
       ∑ a∈inPairs (s+1),centeredProduct p a.1 x:=by
  refine sum_nbij' (fun a:Finset J×J=>(insert a.2 a.1,a.2)) (fun a:Finset J×J=>(a.1.erase a.2,a.2)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨c,h⟩:=(out_pairs_mem s a).mp ha
    apply (in_pairs_mem (s+1) _).mpr
    simp [card_insert_of_notMem h,c]
  · intro a ha
    obtain ⟨c,h⟩:=(in_pairs_mem (s+1) a).mp ha
    apply (out_pairs_mem s _).mpr
    simp [card_erase_of_mem h,c]
  · intro a ha
    have h: a.2∉a.1:=((out_pairs_mem s a).mp ha).2
    exact Prod.ext (erase_insert h) rfl
  · intro a ha
    have h:a.2∈a.1:=((in_pairs_mem (s+1) a).mp ha).2
    exact Prod.ext (insert_erase h) rfl
  · intro a ha
    unfold centeredProduct
    rw [prod_insert ((out_pairs_mem s a).mp ha).2]
theorem centered_in_pair_sum (p:ℝ) (s:ℕ) (x:J→Bool):
    (∑ a∈inPairs s,centeredProduct p a.1 x)=(s:ℝ)*centeredLevel p s x:=by
  have E:(∑ a∈inPairs s,centeredProduct p a.1 x)=
      ∑ S∈(univ:Finset J).powersetCard s,∑ i∈S,centeredProduct p S x:=by
    apply sum_finset_product
    intro p
    simp [in_pairs_mem,mem_powersetCard_univ]
  rw [E,centeredLevel,mul_sum]
  apply sum_congr rfl;intro S hS
  simp [nsmul_eq_mul,(mem_powersetCard.mp hS).2]
theorem centered_out_pair_sum (p:ℝ) (s:ℕ) (x:J→Bool) (hs:s≤Fintype.card J):
    (∑ a∈outPairs s,centeredProduct p a.1 x)=((Fintype.card J:ℝ)-(s:ℝ))*centeredLevel p s x:=by
  have E:(∑ a∈outPairs s,centeredProduct p a.1 x)=
      ∑ S∈(univ:Finset J).powersetCard s,∑ i∈Sᶜ,centeredProduct p S x:=by
    apply sum_finset_product
    intro p
    simp [out_pairs_mem,mem_powersetCard_univ]
  rw [E,centeredLevel,mul_sum]
  apply sum_congr rfl;intro S hS
  simp [nsmul_eq_mul,card_compl,(mem_powersetCard.mp hS).2,Nat.cast_sub hs]
theorem centered_in_pair_erasure (p:ℝ) (s:ℕ) (x:J→Bool):
    (∑ a∈inPairs (s+1),centeredProduct p (a.1.erase a.2) x)=
       ∑ a∈outPairs s,centeredProduct p a.1 x:=by
  refine sum_nbij' (fun a:Finset J×J=>(a.1.erase a.2,a.2)) (fun a:Finset J×J=>(insert a.2 a.1,a.2)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨c,h⟩:=(in_pairs_mem (s+1) a).mp ha
    apply (out_pairs_mem s _).mpr
    simp [card_erase_of_mem h,c]
  · intro a ha
    obtain ⟨c,h⟩:=(out_pairs_mem s a).mp ha
    apply (in_pairs_mem (s+1) _).mpr
    simp [card_insert_of_notMem h,c]
  · intro a ha
    exact Prod.ext (insert_erase ((in_pairs_mem (s+1) a).mp ha).2) rfl
  · intro a ha
    exact Prod.ext (erase_insert ((out_pairs_mem s a).mp ha).2) rfl
  · intro a ha
    rfl
theorem centered_product_multiply_member (p:ℝ) (x:J→Bool) (S:Finset J) (i:J) (hi:i∈S):
    centeredBit p (x i)*centeredProduct p S x=
      (1-2*p)*centeredProduct p S x+p*(1-p)*centeredProduct p (S.erase i) x:=by
  have H:centeredProduct p S x=centeredBit p (x i)*centeredProduct p (S.erase i) x:=by
    unfold centeredProduct
    nth_rw 1 [←insert_erase hi]
    rw [prod_insert (notMem_erase _ _)]
  rw [H,show centeredBit p (x i)*(centeredBit p (x i)*centeredProduct p (S.erase i) x)=
    centeredBit p (x i)^2*centeredProduct p (S.erase i) x by ring,centered_bit_quadratic]
  ring
theorem centered_level_recurrence (p:ℝ) (s:ℕ) (x:J→Bool) (hs:s≤Fintype.card J):
    (∑ i:J,centeredBit p (x i))*centeredLevel p (s+1) x=
       (s+2:ℕ)*centeredLevel p (s+2) x+
       (1-2*p)*(s+1:ℕ)*centeredLevel p (s+1) x+
       p*(1-p)*((Fintype.card J:ℝ)-(s:ℝ))*centeredLevel p s x:=by
  let A:Finset (Finset J×J):=(univ:Finset J).powersetCard (s+1) ×ˢ (univ:Finset J)
  have H:(∑ i:J,centeredBit p (x i))*centeredLevel p (s+1) x=
      ∑ a∈A,centeredBit p (x a.2)*centeredProduct p a.1 x:=by
    unfold centeredLevel A
    rw [mul_comm,sum_product,sum_mul]
    apply sum_congr rfl;intro S _
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [H,←sum_filter_add_sum_filter_not A (fun a=>a.2∈a.1)]
  change (∑ a∈inPairs (s+1),centeredBit p (x a.2)*centeredProduct p a.1 x)+(∑ a∈outPairs (s+1),centeredBit p (x a.2)*centeredProduct p a.1 x)=_
  have E:(∑ a∈inPairs (s+1),centeredBit p (x a.2)*centeredProduct p a.1 x)=
      (1-2*p)*(∑ a∈inPairs (s+1),centeredProduct p a.1 x)+p*(1-p)*(∑ a∈inPairs (s+1),centeredProduct p (a.1.erase a.2) x):=by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun a ha=>centered_product_multiply_member p x a.1 a.2 ((in_pairs_mem (s+1) a).mp ha).2)
  rw [E,centered_in_pair_erasure,centered_out_pair_insertion,centered_in_pair_sum,centered_out_pair_sum p s x hs,centered_in_pair_sum]
  push_cast
  ring
def centeredMonic (p:ℝ) (s:ℕ) (x:J→Bool):ℝ:=(s.factorial:ℝ)*centeredLevel p s x
theorem centered_monic_recurrence (p:ℝ) (s:ℕ) (x:J→Bool) (hs:s≤Fintype.card J):
    centeredMonic p (s+2) x=((∑ i:J,centeredBit p (x i))-(1-2*p)*(s+1:ℕ))*centeredMonic p (s+1) x-
      p*(1-p)*((s:ℝ)+1)*((Fintype.card J:ℝ)-(s:ℝ))*centeredMonic p s x:=by
  have H:=centered_level_recurrence p s x hs
  unfold centeredMonic
  rw [show s+2=(s+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ s]
  push_cast
  have E:=congrArg (fun z:ℝ=>z*((s+1).factorial:ℝ)) H
  rw [Nat.factorial_succ s] at E
  push_cast at E
  linarith
#print axioms centered_level_zero
#print axioms centered_level_one
#print axioms centered_out_pair_insertion
#print axioms centered_in_pair_sum
#print axioms centered_out_pair_sum
#print axioms centered_in_pair_erasure
#print axioms centered_product_multiply_member
#print axioms centered_level_recurrence
#print axioms centered_monic_recurrence
end
end DecisionDispatch
