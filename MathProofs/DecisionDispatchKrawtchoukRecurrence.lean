import MathProofs.DecisionDispatchKrawtchoukNorm
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def inPairs (s:ℕ):Finset (Finset J×J):=
  ((univ:Finset J).powersetCard s ×ˢ (univ:Finset J)).filter (fun a=>a.2∈a.1)
def outPairs (s:ℕ):Finset (Finset J×J):=
  ((univ:Finset J).powersetCard s ×ˢ (univ:Finset J)).filter (fun a=>a.2∉a.1)
theorem in_pairs_mem (s:ℕ) (a:Finset J×J):a∈inPairs s ↔ a.1.card=s ∧ a.2∈a.1:=by
  simp [inPairs,mem_powersetCard_univ]
theorem out_pairs_mem (s:ℕ) (a:Finset J×J):a∈outPairs s ↔ a.1.card=s ∧ a.2∉a.1:=by
  simp [outPairs,mem_powersetCard_univ]
theorem level_walsh_zero (x:J→Bool):levelWalsh 0 x=1:=by simp [levelWalsh,walsh]
theorem level_walsh_one (x:J→Bool):levelWalsh 1 x=∑ i:J,bitSign (x i):=by
  unfold levelWalsh
  rw [powersetCard_one]
  rw [sum_map]
  simp [walsh]
theorem out_pair_insertion (s:ℕ) (x:J→Bool):
    (∑ a∈outPairs s,bitSign (x a.2)*walsh a.1 x)=
       ∑ a∈inPairs (s+1),walsh a.1 x:=by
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
    unfold walsh
    rw [prod_insert ((out_pairs_mem s a).mp ha).2]
theorem in_pair_erasure (s:ℕ) (x:J→Bool):
    (∑ a∈inPairs (s+1),bitSign (x a.2)*walsh a.1 x)=
       ∑ a∈outPairs s,walsh a.1 x:=by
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
    have h: a.2∈a.1:=((in_pairs_mem (s+1) a).mp ha).2
    rw [←walsh_toggle, toggleSet,if_pos h]
theorem in_pair_sum (s:ℕ) (x:J→Bool):
    (∑ a∈inPairs s,walsh a.1 x)=(s:ℝ)*levelWalsh s x:=by
  have E:(∑ a∈inPairs s,walsh a.1 x)=
      ∑ S∈(univ:Finset J).powersetCard s,∑ i∈S,walsh S x:=by
    apply sum_finset_product
    intro p
    simp [in_pairs_mem,mem_powersetCard_univ]
  rw [E,levelWalsh,mul_sum]
  apply sum_congr rfl;intro S hS
  simp [nsmul_eq_mul,(mem_powersetCard.mp hS).2]
theorem out_pair_sum (s:ℕ) (x:J→Bool) (hs:s≤Fintype.card J):
    (∑ a∈outPairs s,walsh a.1 x)=((Fintype.card J:ℝ)-(s:ℝ))*levelWalsh s x:=by
  have E:(∑ a∈outPairs s,walsh a.1 x)=
      ∑ S∈(univ:Finset J).powersetCard s,∑ i∈Sᶜ,walsh S x:=by
    apply sum_finset_product
    intro p
    simp [out_pairs_mem,mem_powersetCard_univ]
  rw [E,levelWalsh,mul_sum]
  apply sum_congr rfl;intro S hS
  simp [nsmul_eq_mul,card_compl,(mem_powersetCard.mp hS).2,Nat.cast_sub hs]
/-- Three-term recurrence of the signed elementary symmetric (Krawtchouk)
polynomials, derived by exact double-counting insertion and erasure. -/
theorem level_walsh_recurrence (s:ℕ) (x:J→Bool) (hs:s≤Fintype.card J):
    (∑ i:J,bitSign (x i))*levelWalsh (s+1) x=
       (s+2:ℕ)*levelWalsh (s+2) x+((Fintype.card J:ℝ)-(s:ℝ))*levelWalsh s x:=by
  let A:Finset (Finset J×J):=(univ:Finset J).powersetCard (s+1) ×ˢ (univ:Finset J)
  have H:(∑ i:J,bitSign (x i))*levelWalsh (s+1) x=
      ∑ a∈A,bitSign (x a.2)*walsh a.1 x:=by
    unfold levelWalsh A
    rw [mul_comm,sum_product,sum_mul]
    apply sum_congr rfl;intro S _
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  rw [H,←sum_filter_add_sum_filter_not A (fun a=>a.2∈a.1)]
  change (∑ a∈inPairs (s+1),bitSign (x a.2)*walsh a.1 x)+(∑ a∈outPairs (s+1),bitSign (x a.2)*walsh a.1 x)=_
  rw [in_pair_erasure,out_pair_insertion,in_pair_sum,out_pair_sum s x hs]
  ring
#print axioms in_pairs_mem
#print axioms out_pairs_mem
#print axioms level_walsh_zero
#print axioms level_walsh_one
#print axioms out_pair_insertion
#print axioms in_pair_erasure
#print axioms in_pair_sum
#print axioms out_pair_sum
#print axioms level_walsh_recurrence
end
end DecisionDispatch
