import MathProofs.DecisionDispatchBiasedRecurrence
namespace DecisionDispatch
open Finset
noncomputable section
variable {J Ω:Type} [Fintype J] [DecidableEq J] [Fintype Ω]
theorem xor_inter_disjoint (S T:Finset J):Disjoint (xorSubset S T) (S∩T):=by
  rw [disjoint_left]
  intro i hi hj
  simp [xorSubset] at hi hj
  tauto
theorem centered_product_expansion (p:ℝ) (S T:Finset J) (x:J→Bool):
    centeredProduct p S x*centeredProduct p T x=
      ∑ U∈(S∩T).powerset,(1-2*p)^U.card*(p*(1-p))^((S∩T)\U).card*centeredProduct p (xorSubset S T∪U) x:=by
  have A:centeredProduct p (S\T) x*centeredProduct p (S∩T) x=centeredProduct p S x:=by
    have H:=prod_sdiff (f:=fun i=>centeredBit p (x i)) (inter_subset_left : S∩T⊆S)
    have E:S\(S∩T)=S\T:=by ext i;simp <;> tauto
    rwa [E] at H
  have B:centeredProduct p (T\S) x*centeredProduct p (S∩T) x=centeredProduct p T x:=by
    have H:=prod_sdiff (f:=fun i=>centeredBit p (x i)) (inter_subset_right : S∩T⊆T)
    have E:T\(S∩T)=T\S:=by ext i;simp <;> tauto
    rwa [E] at H
  have D:Disjoint (S\T) (T\S):=by
    rw [disjoint_left];intro i a b
    exact (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have C:centeredProduct p (S\T) x*centeredProduct p (T\S) x=centeredProduct p (xorSubset S T) x:=
    (prod_union D).symm
  calc
    _=(centeredProduct p (S\T) x*centeredProduct p (T\S) x)*(centeredProduct p (S∩T) x)^2:=by rw [←A,←B];ring
    _=centeredProduct p (xorSubset S T) x*(∏ i∈S∩T,((1-2*p)*centeredBit p (x i)+p*(1-p))):=by
      rw [C];unfold centeredProduct
      rw [←prod_pow]
      simp_rw [centered_bit_quadratic]
    _=_:=by
      rw [prod_add,mul_sum]
      apply sum_congr rfl;intro U hU
      rw [prod_mul_distrib,prod_const,prod_const]
      have H:Disjoint (xorSubset S T) U:=(xor_inter_disjoint S T).mono_right (mem_powerset.mp hU)
      have E:centeredProduct p (xorSubset S T) x*centeredProduct p U x=centeredProduct p (xorSubset S T∪U) x:=(prod_union H).symm
      rw [←E];unfold centeredProduct;ring
theorem biased_product_orthogonal (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k:ℕ)
    (ps:∑ ω,μ ω=1) (M:biasedMoments p μ F k) (S T:Finset J) (h:S.card+T.card≤k):
    (∑ ω,μ ω*centeredProduct p S (F ω)*centeredProduct p T (F ω))=
      if S=T then (p*(1-p))^S.card else 0:=by
  simp_rw [mul_assoc,centered_product_expansion,mul_sum]
  rw [sum_comm]
  have E(U:Finset J):(∑ ω,μ ω*((1-2*p)^U.card*(p*(1-p))^((S∩T)\U).card*centeredProduct p (xorSubset S T∪U) (F ω)))=
      (1-2*p)^U.card*(p*(1-p))^((S∩T)\U).card*(∑ ω,μ ω*centeredProduct p (xorSubset S T∪U) (F ω)):=by
    rw [mul_sum];apply sum_congr rfl;intro ω _;ring
  simp_rw [E]
  have bound_card (U:Finset J) (hu:U∈(S∩T).powerset):(xorSubset S T∪U).card≤k:=by
    have sub:xorSubset S T∪U⊆S∪T:=by
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · simp [xorSubset] at hi;exact mem_union.mpr (hi.elim (fun x=>Or.inl x.1) (fun x=>Or.inr x.1))
      · exact mem_union.mpr (Or.inl (mem_inter.mp ((mem_powerset.mp hu) hi)).1)
    exact (card_le_card sub).trans ((card_union_le S T).trans h)
  by_cases H:S=T
  · subst T
    rw [if_pos rfl,(xor_subset_empty S S).mpr rfl,inter_self]
    simp only [empty_union]
    rw [sum_eq_single ∅]
    · simp [centeredProduct,ps]
    · intro U hu hne
      rw [M U (nonempty_iff_ne_empty.mpr hne) ((card_le_card (mem_powerset.mp hu)).trans (by omega)),mul_zero]
    · simp
  · rw [if_neg H]
    apply sum_eq_zero
    intro U hu
    have Z:(xorSubset S T∪U).Nonempty:=by
      have N:(xorSubset S T).Nonempty:=nonempty_iff_ne_empty.mpr (fun h'=>H ((xor_subset_empty S T).mp h'))
      exact N.mono subset_union_left
    rw [M _ Z (bound_card U hu),mul_zero]
theorem biased_level_norm (p:ℝ) (μ:Ω→ℝ) (F:Ω→J→Bool) (k s:ℕ) (ps:∑ ω,μ ω=1)
    (M:biasedMoments p μ F k) (h:2*s≤k):
    (∑ ω,μ ω*(centeredLevel p s (F ω))^2)=(Nat.choose (Fintype.card J) s:ℝ)*(p*(1-p))^s:=by
  let A:Finset (Finset J):=(univ:Finset J).powersetCard s
  have H(S T:Finset J)(hs:S∈A)(ht:T∈A):
      (∑ ω,μ ω*centeredProduct p S (F ω)*centeredProduct p T (F ω))=if S=T then (p*(1-p))^s else 0:=by
    have X:S.card=s:=(mem_powersetCard.mp hs).2
    have Y:T.card=s:=(mem_powersetCard.mp ht).2
    have Z:=biased_product_orthogonal p μ F k ps M S T (by omega)
    simpa only [X] using Z
  calc
    _ = ∑ ω,∑ S∈A,∑ T∈A,μ ω*centeredProduct p S (F ω)*centeredProduct p T (F ω):=by
      apply sum_congr rfl;intro ω _
      unfold centeredLevel
      change μ ω*(∑ S∈A,centeredProduct p S (F ω))^2=_
      rw [pow_two,sum_mul,mul_sum]
      apply sum_congr rfl;intro S _
      rw [mul_sum,mul_sum]
      apply sum_congr rfl;intro T _;ring
    _ = ∑ S∈A,∑ T∈A,∑ ω,μ ω*centeredProduct p S (F ω)*centeredProduct p T (F ω):=by
      rw [sum_comm]
      apply sum_congr rfl;intro S _;rw [sum_comm]
    _ = (A.card:ℝ)*(p*(1-p))^s:=by
      calc
        _=∑ S∈A,(p*(1-p))^s:=by
          apply sum_congr rfl;intro S hs
          calc
            _=∑ T∈A,if S=T then (p*(1-p))^s else 0:=sum_congr rfl (fun T ht=>H S T hs ht)
            _=_:=by simp [eq_comm,hs]
        _=_:=by simp [nsmul_eq_mul]
    _=_:=by simp [A,card_powersetCard]
#print axioms xor_inter_disjoint
#print axioms centered_product_expansion
#print axioms biased_product_orthogonal
#print axioms biased_level_norm
end
end DecisionDispatch
