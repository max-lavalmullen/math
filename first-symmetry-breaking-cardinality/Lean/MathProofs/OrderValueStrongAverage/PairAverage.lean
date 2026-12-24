import MathProofs.OrderValueStrongAverage.BlockAverage
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

def pairAvg (A B:Finset α)(a b:ℕ)(f:Finset α→Finset α→ℝ):ℝ:=
  subsetAvg A a (fun S=>subsetAvg B b (fun T=>f S T))

theorem pairAvg_swap (A B:Finset α)(a b:ℕ)(f:Finset α→Finset α→ℝ):
    pairAvg A B a b f=pairAvg B A b a (fun T S=>f S T):=by
  unfold pairAvg subsetAvg
  simp only [←sum_div]
  rw [div_right_comm,sum_comm]

theorem subsetAvg_add' (A:Finset α)(a:ℕ)(f g:Finset α→ℝ):
    subsetAvg A a (fun S=>f S+g S)=subsetAvg A a f+subsetAvg A a g:=by
  simp [subsetAvg,sum_add_distrib,add_div]

theorem subsetAvg_mul' (A:Finset α)(a:ℕ)(z:ℝ)(f:Finset α→ℝ):
    subsetAvg A a (fun S=>z*f S)=z*subsetAvg A a f:=by
  unfold subsetAvg
  rw [←mul_sum,mul_div_assoc]

theorem subsetAvg_const' (A:Finset α)(a:ℕ)(ha:a≤A.card)(z:ℝ):
    subsetAvg A a (fun _=>z)=z:=by
  have K:0<(A.card.choose a:ℝ):=by exact_mod_cast Nat.choose_pos ha
  unfold subsetAvg
  simp [card_powersetCard,nsmul_eq_mul,K.ne']

theorem pairAvg_congr (A B:Finset α)(a b:ℕ)(f g:Finset α→Finset α→ℝ)
    (h:∀ S∈A.powersetCard a,∀ T∈B.powersetCard b,f S T=g S T):
    pairAvg A B a b f=pairAvg A B a b g:=by
  unfold pairAvg subsetAvg
  apply congrArg (fun z:ℝ=>z/(A.card.choose a:ℝ))
  apply sum_congr rfl
  intro S hs
  apply congrArg (fun z:ℝ=>z/(B.card.choose b:ℝ))
  exact sum_congr rfl (h S hs)

theorem pairAvg_mono (A B:Finset α)(a b:ℕ)(f g:Finset α→Finset α→ℝ)
    (h:∀ S∈A.powersetCard a,∀ T∈B.powersetCard b,f S T≤g S T):
    pairAvg A B a b f≤pairAvg A B a b g:=by
  unfold pairAvg subsetAvg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro S hs
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum (h S hs)

theorem pairAvg_add (A B:Finset α)(a b:ℕ)(f g:Finset α→Finset α→ℝ):
    pairAvg A B a b (fun S T=>f S T+g S T)=pairAvg A B a b f+pairAvg A B a b g:=by
  simp only [pairAvg,subsetAvg_add']

theorem pairAvg_mul (A B:Finset α)(a b:ℕ)(z:ℝ)(f:Finset α→Finset α→ℝ):
    pairAvg A B a b (fun S T=>z*f S T)=z*pairAvg A B a b f:=by
  simp only [pairAvg,subsetAvg_mul']

theorem pairAvg_left (A B:Finset α)(a b:ℕ)(hb:b≤B.card)(f:Finset α→ℝ):
    pairAvg A B a b (fun S _=>f S)=subsetAvg A a f:=by
  simp [pairAvg,subsetAvg_const' B b hb]

theorem pairAvg_right (A B:Finset α)(a b:ℕ)(ha:a≤A.card)(f:Finset α→ℝ):
    pairAvg A B a b (fun _ T=>f T)=subsetAvg B b f:=by
  rw [pairAvg_swap,pairAvg_left B A b a ha]

theorem pairAvg_delA (A B:Finset α)(a b:ℕ)(ha:a+1≤A.card)(f:Finset α→Finset α→ℝ):
    pairAvg A B (a+1) b (fun S T=>∑ i∈S,f (S.erase i) T)=
      ((a:ℝ)+1)*pairAvg A B a b f:=by
  rw [pairAvg_swap A B (a+1) b]
  have h:(fun T=>subsetAvg A (a+1) (fun S=>∑ i∈S,f (S.erase i) T))=
      (fun T=>((a:ℝ)+1)*subsetAvg A a (fun S=>f S T)):=by
    funext T
    exact subsetAvg_delete_sum A a ha (fun S=>f S T)
  unfold pairAvg
  rw [h,subsetAvg_mul']
  congr 1
  exact pairAvg_swap B A b a (fun T S=>f S T)

theorem pairAvg_delB (A B:Finset α)(a b:ℕ)(hb:b+1≤B.card)(f:Finset α→Finset α→ℝ):
    pairAvg A B a (b+1) (fun S T=>∑ i∈T,f S (T.erase i))=
      ((b:ℝ)+1)*pairAvg A B a b f:=by
  unfold pairAvg
  simp only [subsetAvg_delete_sum B b hb,subsetAvg_mul']

theorem pairAvg_delA' (A B:Finset α)(a b:ℕ)(ha:a≤A.card)(f:Finset α→Finset α→ℝ):
    pairAvg A B a b (fun S T=>∑ i∈S,f (S.erase i) T)=
      (a:ℝ)*pairAvg A B (a-1) b f:=by
  cases a with
  | zero=>simp [pairAvg,subsetAvg_zero,subsetAvg]
  | succ a=>simpa using pairAvg_delA A B a b ha f

theorem pairAvg_delB' (A B:Finset α)(a b:ℕ)(hb:b≤B.card)(f:Finset α→Finset α→ℝ):
    pairAvg A B a b (fun S T=>∑ i∈T,f S (T.erase i))=
      (b:ℝ)*pairAvg A B a (b-1) f:=by
  cases b with
  | zero=>simp [pairAvg,subsetAvg_zero,subsetAvg]
  | succ b=>simpa using pairAvg_delB A B a b hb f

theorem pairAvg_union_delete (A B:Finset α)(disj:Disjoint A B)(a b:ℕ)
    (ha:a≤A.card)(hb:b≤B.card)(f:Finset α→ℝ):
    pairAvg A B a b (fun S T=>∑ i∈S∪T,f ((S∪T).erase i))=
      (a:ℝ)*pairAvg A B (a-1) b (fun S T=>f (S∪T))+
      (b:ℝ)*pairAvg A B a (b-1) (fun S T=>f (S∪T)):=by
  have eq:=pairAvg_congr A B a b (fun S T=>∑ i∈S∪T,f ((S∪T).erase i))
      (fun S T=>(∑ i∈S,f ((S.erase i)∪T))+(∑ i∈T,f (S∪(T.erase i)))) (by
        intro S hs T ht
        have ss: S⊆A:=(mem_powersetCard.mp hs).1
        have tt: T⊆B:=(mem_powersetCard.mp ht).1
        have dj:Disjoint S T:=disj.mono ss tt
        change (∑ i∈S∪T,f ((S∪T).erase i))=(∑ i∈S,f ((S.erase i)∪T))+(∑ i∈T,f (S∪(T.erase i)))
        rw [sum_union dj]
        congr 1
        · apply sum_congr rfl;intro i hi
          congr 1;ext j
          have ni:i∉T:=fun h=>disjoint_left.mp dj hi h
          simp [mem_erase,mem_union]
          by_cases h:j=i <;> simp_all
        · apply sum_congr rfl;intro i hi
          congr 1;ext j
          have ni:i∉S:=fun h=>disjoint_left.mp dj h hi
          simp [mem_erase,mem_union]
          by_cases h:j=i <;> simp_all)
  rw [eq,pairAvg_add,pairAvg_delA' A B a b ha (fun S T=>f (S∪T)),pairAvg_delB' A B a b hb (fun S T=>f (S∪T))]

#print axioms pairAvg_union_delete
end
end StrongAverage
end HeterogeneousSure
end OrderValue
