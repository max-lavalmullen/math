import MathProofs.OrderValueStrongAverage.CountCut
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

def blockProduct (A:ι→Finset α)(k:ι→ℕ):Finset (ι→Finset α):=
  Fintype.piFinset (fun i=>(A i).powersetCard (k i))

def blockUnion (S:ι→Finset α):Finset α:=univ.biUnion S

def blockCount (A:ι→Finset α)(S:Finset α)(i:ι):ℕ:=(S∩A i).card

def countGrid (A:ι→Finset α):Finset (ι→ℕ):=
  Fintype.piFinset (fun i=>range ((A i).card+1))

theorem mem_blockProduct {A:ι→Finset α}{k:ι→ℕ}{S:ι→Finset α}:
    S∈blockProduct A k ↔ ∀ i,S i⊆A i ∧ (S i).card=k i:=by
  simp [blockProduct,Fintype.mem_piFinset,mem_powersetCard]

theorem mem_countGrid {A:ι→Finset α}{k:ι→ℕ}:
    k∈countGrid A ↔ ∀ i,k i≤(A i).card:=by
  simp [countGrid,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

theorem blockProduct_card (A:ι→Finset α)(k:ι→ℕ):
    (blockProduct A k).card=∏ i,(A i).card.choose (k i):=by
  simp [blockProduct,Fintype.card_piFinset,card_powersetCard]

theorem blockUnion_sub {A S:ι→Finset α}(h:∀ i,S i⊆A i):
    blockUnion S⊆blockUnion A:=by
  unfold blockUnion
  exact biUnion_subset.mpr (fun i _=> (h i).trans (fun x hx=>mem_biUnion.mpr ⟨i,mem_univ _,hx⟩))

theorem blockUnion_disjoint {A S:ι→Finset α}(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (h:∀ i,S i⊆A i):
    (↑(univ:Finset ι):Set ι).PairwiseDisjoint S:=by
  intro i hi j hj neq
  exact (dj neq).mono (h i) (h j)

theorem blockUnion_card {A S:ι→Finset α}(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (h:∀ i,S i⊆A i):
    (blockUnion S).card=∑ i,(S i).card:=by
  exact card_biUnion (blockUnion_disjoint dj h)

theorem blockUnion_inter {A S:ι→Finset α}(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (h:∀ i,S i⊆A i)(i:ι):
    blockUnion S ∩ A i=S i:=by
  ext x
  constructor
  · intro hx
    obtain ⟨hu,ha⟩:=mem_inter.mp hx
    obtain ⟨j,_,hj⟩:=mem_biUnion.mp hu
    by_cases e:j=i
    · simpa [e] using hj
    · exact False.elim (disjoint_left.mp (dj e) (h j hj) ha)
  · intro hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,h i hx⟩

theorem blockUnion_split {A:ι→Finset α}{S:Finset α}(h:S⊆blockUnion A):
    blockUnion (fun i=>S∩A i)=S:=by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hx
    exact (mem_inter.mp hi).1
  · intro hx
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp (h hx)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,hi⟩⟩

theorem blockCount_sum {A:ι→Finset α}{S:Finset α}
    (dj:Pairwise (fun i j=>Disjoint (A i) (A j)))(h:S⊆blockUnion A):
    ∑ i,blockCount A S i=S.card:=by
  unfold blockCount
  rw [←blockUnion_card dj (fun i=>inter_subset_right : ∀ i,S∩A i⊆A i),blockUnion_split h]

theorem blockProduct_union_bij (A:ι→Finset α)(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (k:ι→ℕ)(r:ℕ)(hr:∑ i,k i=r)(f:Finset α→ℝ):
    (∑ S∈((blockUnion A).powersetCard r).filter (fun S=>blockCount A S=k),f S)=
      ∑ T∈blockProduct A k,f (blockUnion T):=by
  classical
  refine sum_bij' (fun S _ i=>S∩A i) (fun T _=>blockUnion T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hs,hk⟩:=mem_filter.mp hS
    apply mem_blockProduct.mpr
    intro i
    exact ⟨inter_subset_right,congrFun hk i⟩
  · intro T hT
    have H:=mem_blockProduct.mp hT
    have sub:=blockUnion_sub (fun i=>(H i).1)
    have cards:=blockUnion_card dj (fun i=>(H i).1)
    rw [show (∑ i,(T i).card)=∑ i,k i by exact sum_congr rfl (fun i _=>(H i).2),hr] at cards
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨sub,cards⟩,?_⟩
    funext i
    simp only [blockCount,blockUnion_inter dj (fun i=>(H i).1),(H i).2]
  · intro S hS
    exact blockUnion_split (mem_powersetCard.mp (mem_filter.mp hS).1).1
  · intro T hT
    funext i
    exact blockUnion_inter dj (fun i=>(mem_blockProduct.mp hT i).1) i
  · intro S hS
    rw [blockUnion_split (mem_powersetCard.mp (mem_filter.mp hS).1).1]

theorem sum_split_multi (A:ι→Finset α)(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (r:ℕ)(f:Finset α→ℝ):
    (∑ S∈(blockUnion A).powersetCard r,f S)=
      ∑ k∈(countGrid A).filter (fun k=>∑ i,k i=r),∑ T∈blockProduct A k,f (blockUnion T):=by
  classical
  rw [←sum_fiberwise_of_maps_to (g:=blockCount A)
    (t:=(countGrid A).filter (fun k=>∑ i,k i=r))
    (fun S hs=>mem_filter.mpr ⟨mem_countGrid.mpr (fun i=>card_le_card inter_subset_right),
      (blockCount_sum dj (mem_powersetCard.mp hs).1).trans (mem_powersetCard.mp hs).2⟩) f]
  exact sum_congr rfl (fun k hk=>blockProduct_union_bij A dj k r (mem_filter.mp hk).2 f)

/-- The probability cell is a product of the uniform block subsets. Isolate
one chosen block while all other block counts are unchanged. -/
theorem sum_blockProduct_coordinate (A:ι→Finset α)(k:ι→ℕ)(j:ι)
    (f:(ι→Finset α)→ℝ):
    (∑ T∈blockProduct A k,f T)=
      ∑ P∈blockProduct A (Function.update k j 0),∑ S∈(A j).powersetCard (k j),
          f (Function.update P j S):=by
  classical
  rw [←sum_product (f:=fun p: (ι→Finset α) × Finset α=>f (Function.update p.1 j p.2))]
  refine sum_bij' (fun T _=>(Function.update T j ∅,T j))
    (fun p _=>Function.update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have H:=mem_blockProduct.mp hT
    apply mem_product.mpr
    refine ⟨mem_blockProduct.mpr ?_,mem_powersetCard.mpr (H j)⟩
    intro i
    by_cases h:i=j
    · subst i;simp
    · simpa [Function.update_of_ne h] using H i
  · intro p hp
    obtain ⟨hP,hS⟩:=mem_product.mp hp
    have H:=mem_blockProduct.mp hP
    apply mem_blockProduct.mpr
    intro i
    by_cases h:i=j
    · subst i;simpa using mem_powersetCard.mp hS
    · simpa [Function.update_of_ne h] using H i
  · intro T hT
    funext i
    by_cases h:i=j <;> simp [h,Function.update_of_ne]
  · intro p hp
    obtain ⟨hP,hS⟩:=mem_product.mp hp
    have hj:(p.1 j).card=0:=by simpa using (mem_blockProduct.mp hP j).2
    have e:p.1 j=∅:=card_eq_zero.mp hj
    apply Prod.ext
    · funext i
      by_cases h:i=j
      · subst i;simp [e]
      · simp [Function.update_of_ne h]
    · simp
  · intro T hT
    congr 1
    funext i
    by_cases h:i=j <;> simp [h,Function.update_of_ne]

def multiAvg (A:ι→Finset α)(k:ι→ℕ)(f:(ι→Finset α)→ℝ):ℝ:=
  (∑ T∈blockProduct A k,f T)/(blockProduct A k).card

theorem blockProduct_card_coordinate (A:ι→Finset α)(k:ι→ℕ)(j:ι):
    ((blockProduct A k).card:ℝ)=
      ((blockProduct A (Function.update k j 0)).card:ℝ)*((A j).card.choose (k j):ℝ):=by
  have H:=sum_blockProduct_coordinate A k j (fun _=> (1:ℝ))
  simpa [card_powersetCard,sum_const,nsmul_eq_mul] using H

theorem multiAvg_coordinate (A:ι→Finset α)(k:ι→ℕ)(j:ι)(f:(ι→Finset α)→ℝ):
    multiAvg A k f=multiAvg A (Function.update k j 0)
      (fun P=>subsetAvg (A j) (k j) (fun S=>f (Function.update P j S))):=by
  unfold multiAvg subsetAvg
  rw [sum_blockProduct_coordinate A k j f,blockProduct_card_coordinate A k j,←sum_div]
  ring

theorem multiAvg_mono (A:ι→Finset α)(k:ι→ℕ)(f g:(ι→Finset α)→ℝ)
    (h:∀ T∈blockProduct A k,f T≤g T):
    multiAvg A k f≤multiAvg A k g:=by
  unfold multiAvg
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem multiAvg_congr (A:ι→Finset α)(k:ι→ℕ)(f g:(ι→Finset α)→ℝ)
    (h:∀ T∈blockProduct A k,f T=g T):
    multiAvg A k f=multiAvg A k g:=by
  unfold multiAvg
  rw [sum_congr rfl h]

theorem multiAvg_add (A:ι→Finset α)(k:ι→ℕ)(f g:(ι→Finset α)→ℝ):
    multiAvg A k (fun T=>f T+g T)=multiAvg A k f+multiAvg A k g:=by
  unfold multiAvg
  rw [sum_add_distrib,add_div]

theorem multiAvg_mul (A:ι→Finset α)(k:ι→ℕ)(z:ℝ)(f:(ι→Finset α)→ℝ):
    multiAvg A k (fun T=>z*f T)=z*multiAvg A k f:=by
  unfold multiAvg
  rw [←mul_sum,mul_div_assoc]

theorem multiAvg_sum {β:Type*}(A:ι→Finset α)(k:ι→ℕ)(I:Finset β)(f:β→(ι→Finset α)→ℝ):
    multiAvg A k (fun T=>∑ j∈I,f j T)=∑ j∈I,multiAvg A k (f j):=by
  unfold multiAvg
  rw [sum_comm,sum_div]

theorem blockProduct_nonempty (A:ι→Finset α)(k:ι→ℕ)(h:∀ i,k i≤(A i).card):
    (blockProduct A k).Nonempty:=by
  unfold blockProduct
  rw [Fintype.piFinset_nonempty]
  intro i
  rw [←card_pos,card_powersetCard]
  exact Nat.choose_pos (h i)

theorem multiAvg_const (A:ι→Finset α)(k:ι→ℕ)(h:∀ i,k i≤(A i).card)(z:ℝ):
    multiAvg A k (fun _=>z)=z:=by
  unfold multiAvg
  rw [sum_const,nsmul_eq_mul]
  have hp:0<((blockProduct A k).card:ℝ):=by exact_mod_cast card_pos.mpr (blockProduct_nonempty A k h)
  exact mul_div_cancel_left₀ z hp.ne'

theorem multiAvg_coordinate_fun (A:ι→Finset α)(k:ι→ℕ)(j:ι)
    (h:∀ i,k i≤(A i).card)(f:Finset α→ℝ):
    multiAvg A k (fun T=>f (T j))=subsetAvg (A j) (k j) f:=by
  rw [multiAvg_coordinate A k j]
  simp only [Function.update_self]
  apply multiAvg_const
  intro i
  by_cases e:i=j
  · subst i;simp
  · simpa [Function.update_of_ne e] using h i

theorem blockUnion_erase_coordinate {A S:ι→Finset α}
    (dj:Pairwise (fun i j=>Disjoint (A i) (A j)))(h:∀ i,S i⊆A i)
    (j:ι)(x:α)(hx:x∈S j):
    blockUnion (Function.update S j ((S j).erase x))=(blockUnion S).erase x:=by
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hy
    by_cases e:i=j
    · subst i
      have hh:y∈(S j).erase x:=by simpa using hi
      obtain ⟨hne,hmem⟩:=mem_erase.mp hh
      exact mem_erase.mpr ⟨hne,mem_biUnion.mpr ⟨j,mem_univ _,hmem⟩⟩
    · have hh:y∈S i:=by simpa [Function.update_of_ne e] using hi
      have hn:y≠x:=by
        intro he
        subst y
        exact disjoint_left.mp (dj e) (h i hh) (h j hx)
      exact mem_erase.mpr ⟨hn,mem_biUnion.mpr ⟨i,mem_univ _,hh⟩⟩
  · intro hy
    obtain ⟨hne,hu⟩:=mem_erase.mp hy
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hu
    apply mem_biUnion.mpr
    refine ⟨i,mem_univ _,?_⟩
    by_cases e:i=j
    · subst i;simpa using mem_erase.mpr ⟨hne,hi⟩
    · simpa [Function.update_of_ne e] using hi

theorem multiAvg_delete_coordinate (A:ι→Finset α)(k:ι→ℕ)(j:ι)
    (h:∀ i,k i≤(A i).card)(f:(ι→Finset α)→ℝ):
    multiAvg A k (fun T=>∑ i∈T j,f (Function.update T j ((T j).erase i)))=
      (k j:ℝ)*multiAvg A (Function.update k j (k j-1)) f:=by
  by_cases hz:k j=0
  · have E:multiAvg A k (fun T=>∑ i∈T j,f (Function.update T j ((T j).erase i)))=multiAvg A k (fun _=>0):=by
      apply multiAvg_congr
      intro T hT
      have hh:(T j).card=0:=(mem_blockProduct.mp hT j).2.trans hz
      simp [card_eq_zero.mp hh]
    rw [E,multiAvg_const A k h,hz,Nat.cast_zero,zero_mul]
  · have hp:0<k j:=by omega
    rw [multiAvg_coordinate A k j,multiAvg_coordinate A (Function.update k j (k j-1)) j]
    have upd:Function.update (Function.update k j (k j-1)) j 0=Function.update k j 0:=by
      funext i;by_cases e:i=j <;> simp [e,Function.update_of_ne]
    rw [upd,Function.update_self,←multiAvg_mul]
    apply multiAvg_congr
    intro P hP
    have eq:∀ S i,Function.update (Function.update P j S) j ((Function.update P j S j).erase i)=
        Function.update P j (S.erase i):=by
      intro S i;funext l;by_cases e:l=j <;> simp [e,Function.update_of_ne]
    simp only [Function.update_self,eq]
    have K:=subsetAvg_delete_sum (A j) (k j-1) (by have hh:=h j;omega : k j-1+1≤(A j).card)
      (fun S=>f (Function.update P j S))
    have hj:k j-1+1=k j:=by omega
    rw [show (k j-1:ℕ)+1=k j from hj] at K
    have hc:((k j-1:ℕ):ℝ)+1=(k j:ℝ):=by exact_mod_cast hj
    simpa [hc] using K

def multiV {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}(M:Recurrences F c B U)
    (A:ι→Finset α)(k:ι→ℕ):ℝ:=multiAvg A k (fun T=>subsetV M (blockUnion T))

def multiG {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}(M:Recurrences F c B U)
    (A:ι→Finset α)(k:ι→ℕ):ℝ:=multiAvg A k (fun T=>subsetG M (blockUnion T))

def multiY (F:ℝ→ℝ)(c:α→NNReal)(B:ℝ)(A:ι→Finset α)(k:ι→ℕ):ℝ:=
  multiAvg A k (fun T=>F (top c (blockUnion T))-B)

theorem multiAvg_union_erase (A:ι→Finset α)(k:ι→ℕ)
    (dj:Pairwise (fun i j=>Disjoint (A i) (A j)))(h:∀ i,k i≤(A i).card)(f:Finset α→ℝ):
    multiAvg A k (fun T=>∑ i∈blockUnion T,f ((blockUnion T).erase i))=
      ∑ j,(k j:ℝ)*multiAvg A (Function.update k j (k j-1)) (fun T=>f (blockUnion T)):=by
  have E:multiAvg A k (fun T=>∑ i∈blockUnion T,f ((blockUnion T).erase i))=
    multiAvg A k (fun T=>∑ j,∑ i∈T j,f (blockUnion (Function.update T j ((T j).erase i)))):=by
    apply multiAvg_congr
    intro T hT
    have H:=mem_blockProduct.mp hT
    rw [show blockUnion T=univ.biUnion T from rfl,sum_biUnion (blockUnion_disjoint dj (fun i=>(H i).1))]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [blockUnion_erase_coordinate dj (fun i=>(H i).1) j i hi]
    rfl
  rw [E,multiAvg_sum]
  exact sum_congr rfl (fun j _=>multiAvg_delete_coordinate A k j h (fun T=>f (blockUnion T)))

theorem multiV_step {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
    (M:Recurrences F c B U)(hF:StageShape F)(act:∀ i∈U,B≤F (c i))
    (A:ι→Finset α)(k:ι→ℕ)(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (cover:blockUnion A⊆U)(h:∀ i,k i≤(A i).card)(pos:0<∑ i,k i):
    ((∑ i,k i:ℕ):ℝ)*multiV M A k =
      ((∑ i,k i:ℕ):ℝ)*multiY F c B A k+
        ∑ j,(k j:ℝ)*multiV M A (Function.update k j (k j-1)):=by
  have E:=multiAvg_congr A k
    (fun T=>((∑ i,k i:ℕ):ℝ)*subsetV M (blockUnion T))
    (fun T=>((∑ i,k i:ℕ):ℝ)*(F (top c (blockUnion T))-B)+
         ∑ i∈blockUnion T,subsetV M ((blockUnion T).erase i)) (by
      intro T hT
      have H:=mem_blockProduct.mp hT
      have sub: blockUnion T⊆U:=(blockUnion_sub (fun i=>(H i).1)).trans cover
      have cd:(blockUnion T).card=∑ i,k i:=(blockUnion_card dj (fun i=>(H i).1)).trans
        (sum_congr rfl (fun i _=>(H i).2))
      have ne:(blockUnion T).Nonempty:=card_pos.mp (by rw [cd];exact pos)
      obtain ⟨i,hi⟩:=ne
      have active:B≤F (top c (blockUnion T)):=(act i (sub hi)).trans (hF.mono (le_top c hi))
      simpa only [cd] using subsetV_rec M (blockUnion T) sub ⟨i,hi⟩ active)
  rw [multiAvg_mul,multiAvg_add,multiAvg_mul,multiAvg_union_erase A k dj h] at E
  exact E

theorem multiG_le_V {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
    (M:Recurrences F c B U)(A:ι→Finset α)(k:ι→ℕ):
    multiG M A k≤multiV M A k:=by
  exact multiAvg_mono A k _ _ (fun T _=>subsetG_le_V M (blockUnion T))

theorem multiG_le_x {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
    (M:Recurrences F c B U)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i∈U,B≤F (c i))(A:ι→Finset α)(k:ι→ℕ)
    (dj:Pairwise (fun i j=>Disjoint (A i) (A j)))(cover:blockUnion A⊆U)
    (ane:∀ i,(A i).Nonempty)(h:∀ i,k i≤(A i).card)(pos:0<∑ i,k i):
    multiG M A k≤(∑ j,(k j:ℝ)*xAvg F B c (A j))/((∑ i,k i:ℕ):ℝ):=by
  have E:=multiAvg_mono A k (fun T=>subsetG M (blockUnion T))
    (fun T=>(∑ j,∑ i∈T j,deficit F B (c i))/((∑ i,k i:ℕ):ℝ)) (by
      intro T hT
      have H:=mem_blockProduct.mp hT
      have sub: blockUnion T⊆U:=(blockUnion_sub (fun i=>(H i).1)).trans cover
      have cd:(blockUnion T).card=∑ i,k i:=(blockUnion_card dj (fun i=>(H i).1)).trans
        (sum_congr rfl (fun i _=>(H i).2))
      have ne:(blockUnion T).Nonempty:=card_pos.mp (by rw [cd];exact pos)
      have K:=subsetG_le_x M hF muB (blockUnion T) sub ne (fun i hi=>act i (sub hi))
      unfold xAvg average at K
      rw [cd,show blockUnion T=univ.biUnion T from rfl,sum_biUnion (blockUnion_disjoint dj (fun i=>(H i).1))] at K
      exact K)
  simp only [div_eq_mul_inv,mul_comm _ (((∑ i,k i:ℕ):ℝ)⁻¹),multiAvg_mul,multiAvg_sum] at E
  have eq:(∑ j,multiAvg A k (fun T=>∑ i∈T j,deficit F B (c i)))=
    ∑ j,(k j:ℝ)*xAvg F B c (A j):=by
    apply sum_congr rfl
    intro j hj
    rw [multiAvg_coordinate_fun A k j h (fun S=>∑ i∈S,deficit F B (c i)),subsetAvg_sum (A j) (ane j) (k j) (h j)]
    rfl
  rw [eq] at E
  simpa only [multiG,div_eq_mul_inv,mul_comm _ (((∑ i,k i:ℕ):ℝ)⁻¹)] using E

def multiWeight (A:ι→Finset α)(k:ι→ℕ):ℚ:=
  if ∑ i,k i=0 then 0 else
    (∏ i,(Nat.fast_choose (A i).card (k i):ℚ))/(Nat.fast_choose (blockUnion A).card (∑ i,k i):ℚ)

theorem multiWeight_nonneg (A:ι→Finset α)(k:ι→ℕ):0≤multiWeight A k:=by
  unfold multiWeight
  split <;> positivity

theorem subsetAvg_multi (A:ι→Finset α)(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (r:ℕ)(rp:0<r)(f:Finset α→ℝ):
    subsetAvg (blockUnion A) r f=
      ∑ k∈(countGrid A).filter (fun k=>∑ i,k i=r),
        (multiWeight A k:ℝ)*multiAvg A k (fun T=>f (blockUnion T)):=by
  unfold subsetAvg
  rw [sum_split_multi A dj r f,sum_div]
  apply sum_congr rfl
  intro k hk
  have H:=mem_filter.mp hk
  have h:=mem_countGrid.mp H.1
  have hp:0<((blockProduct A k).card:ℝ):=by exact_mod_cast card_pos.mpr (blockProduct_nonempty A k h)
  simp only [multiWeight,H.2,Nat.ne_of_gt rp,if_false,Rat.cast_div,Rat.cast_prod,Rat.cast_natCast,←Nat.choose_eq_fast_choose,multiAvg]
  rw [←Nat.cast_prod,←blockProduct_card]
  by_cases hz:((blockUnion A).card.choose r:ℝ)=0
  · simp [hz]
  · field_simp [hp.ne',hz] <;> ring

theorem total_multiAvg (A:ι→Finset α)(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (f:Finset α→ℝ):
    (∑ r∈range (blockUnion A).card,subsetAvg (blockUnion A) (r+1) f)=
      ∑ k∈countGrid A,(multiWeight A k:ℝ)*multiAvg A k (fun T=>f (blockUnion T)):=by
  classical
  have E:(∑ r∈range (blockUnion A).card,subsetAvg (blockUnion A) (r+1) f)=
      ∑ r∈range (blockUnion A).card,∑ k∈(countGrid A).filter (fun k=>∑ i,k i=r+1),
        (multiWeight A k:ℝ)*multiAvg A k (fun T=>f (blockUnion T)):=by
    exact sum_congr rfl (fun r _=>subsetAvg_multi A dj (r+1) (by omega) f)
  rw [E]
  let g(k:ι→ℕ):ℝ:=(multiWeight A k:ℝ)*multiAvg A k (fun T=>f (blockUnion T))
  let P:Finset (ι→ℕ):=(countGrid A).filter (fun k=>0<∑ i,k i)
  have bd(k:ι→ℕ)(hk:k∈countGrid A):∑ i,k i≤(blockUnion A).card:=by
    rw [blockUnion_card dj (fun i=>subset_refl _)]
    exact sum_le_sum (fun i _=>mem_countGrid.mp hk i)
  have F:(∑ r∈range (blockUnion A).card,∑ k∈(countGrid A).filter (fun k=>∑ i,k i=r+1),g k)=
      ∑ k∈P,g k:=by
    rw [←sum_fiberwise_of_maps_to (g:=fun k:ι→ℕ=>(∑ i,k i)-1)
      (t:=range (blockUnion A).card) (fun k hk=>mem_range.mpr (by
        have h:=mem_filter.mp hk;have H:=bd k h.1;change (∑ i,k i)-1<(blockUnion A).card;omega)) g]
    apply sum_congr rfl
    intro r hr
    congr 1
    ext k
    simp only [P,mem_filter]
    constructor <;> (intro h;obtain ⟨hk,hh⟩:=h;refine ⟨?_,?_⟩)
    · exact ⟨hk,by omega⟩
    · omega
    · exact hk.1
    · omega
  change _=∑ k∈countGrid A,g k
  rw [F]
  unfold P
  apply sum_filter_of_ne
  intro k hk hne
  by_contra! h
  have eq:∑ i,k i=0:=by omega
  simp only [g,multiWeight,eq,if_true,Rat.cast_zero,zero_mul,ne_eq,not_true_eq_false] at hne

def multiRank {m n:ℕ}(A:Fin n→Finset (Fin m))(k:Fin n→ℕ)(i:Fin m):ℚ:=
  let T:Finset (Fin n):=univ.filter (fun j=>0<k j)
  if e:T.Nonempty then
    let j:=T.min' e
    maxCoeff (A j) (k j) i
  else 0

def multiProfileY {m n:ℕ}(F:ℝ→ℝ)(c:Fin m→NNReal)(B:ℝ)(A:Fin n→Finset (Fin m))(k:Fin n→ℕ):ℝ:=
  if ∑ j,k j=0 then 0 else multiY F c B A k

theorem multiProfile_rank {m n:ℕ}(F:ℝ→ℝ)(c:Fin m→NNReal)(B:ℝ)
    (A:Fin n→Finset (Fin m))(k:Fin n→ℕ)(h:∀ i,k i≤(A i).card)
    (order:∀ a b,a<b→∀ i∈A a,∀ j∈A b,i≤j)(sort:Antitone c):
    multiProfileY F c B A k=∑ i:Fin m,(multiRank A k i:ℝ)*surplus F B (c i):=by
  let T:Finset (Fin n):=univ.filter (fun j=>0<k j)
  by_cases e:T.Nonempty
  · let j:=T.min' e
    have jp:0<k j:=(mem_filter.mp (min'_mem T e)).2
    have pos:0<∑ i,k i:=(lt_of_lt_of_le jp (single_le_sum (fun i _=>Nat.zero_le (k i)) (mem_univ j)))
    have eq:multiY F c B A k=multiAvg A k (fun S=>F (top c (S j))-B):=by
      unfold multiY
      apply multiAvg_congr
      intro S hS
      have K:=mem_blockProduct.mp hS
      have jn:(S j).Nonempty:=card_pos.mp (by rw [(K j).2];exact jp)
      obtain ⟨i,hi⟩:=jn
      have topEq:top c (blockUnion S)=top c (S j):=by
        apply le_antisymm _ (top_mono c (fun x hx=>mem_biUnion.mpr ⟨j,mem_univ _,hx⟩))
        apply top_le c (NNReal.coe_nonneg _)
        intro x hx
        obtain ⟨l,_,hl⟩:=mem_biUnion.mp hx
        by_cases hlj:l=j
        · exact le_top c (by simpa [hlj] using hl)
        · have lp:0<k l:=by rw [←(K l).2];exact card_pos.mpr ⟨x,hl⟩
          have jl:j≤l:=min'_le T l (mem_filter.mpr ⟨mem_univ _,lp⟩)
          have jr:j<l:=lt_of_le_of_ne jl (Ne.symm hlj)
          exact (show (c x:ℝ)≤c i from by exact_mod_cast sort (order j l jr i ((K j).1 hi) x ((K l).1 hl))).trans (le_top c hi)
      rw [topEq]
    simp only [multiProfileY,Nat.ne_of_gt pos,if_false,multiRank,show (univ.filter (fun j=>0<k j):Finset (Fin n)).Nonempty from e,dif_pos]
    rw [eq,multiAvg_coordinate_fun A k j h (fun S=>F (top c S)-B),avg_rank_max_partial (A j) c sort F B (k j) jp]
  · have all:∀ j,k j=0:=by
      intro j
      by_contra! h'
      exact e ⟨j,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero h'⟩⟩
    simp [multiProfileY,multiRank,all]

theorem multiGrid_shift (A:ι→Finset α)(j:ι)(β Z:(ι→ℕ)→ℝ)
    (h0:∀ k,k j=0→β k=0):
    (∑ k∈countGrid A,β k*Z (Function.update k j (k j-1)))=
      ∑ k∈countGrid A,(if k j<(A j).card then β (Function.update k j (k j+1)) else 0)*Z k:=by
  classical
  let P:Finset (ι→ℕ):=(countGrid A).filter (fun k=>0<k j)
  let Q:Finset (ι→ℕ):=(countGrid A).filter (fun k=>k j<(A j).card)
  have L:(∑ k∈P,β k*Z (Function.update k j (k j-1)))=
      ∑ k∈countGrid A,β k*Z (Function.update k j (k j-1)):=by
    unfold P
    apply sum_filter_of_ne
    intro k hk hn
    by_contra! h
    exact hn (by rw [h0 k (by omega),zero_mul])
  have R:(∑ k∈Q,(if k j<(A j).card then β (Function.update k j (k j+1)) else 0)*Z k)=
      ∑ k∈countGrid A,(if k j<(A j).card then β (Function.update k j (k j+1)) else 0)*Z k:=by
    unfold Q
    apply sum_filter_of_ne
    intro k hk hn
    by_contra! h
    exact hn (by rw [if_neg (by omega),zero_mul])
  rw [←L,←R]
  refine sum_bij' (fun k _=>Function.update k j (k j-1)) (fun k _=>Function.update k j (k j+1)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hgrid,hp⟩:=mem_filter.mp hk
    have H:=mem_countGrid.mp hgrid
    apply mem_filter.mpr
    refine ⟨mem_countGrid.mpr ?_,?_⟩
    · intro i
      by_cases e:i=j
      · subst i;have h:=H j;simp;omega
      · simpa [Function.update_of_ne e] using H i
    · have h:=H j;simp;omega
  · intro k hk
    obtain ⟨hgrid,hp⟩:=mem_filter.mp hk
    have H:=mem_countGrid.mp hgrid
    apply mem_filter.mpr
    refine ⟨mem_countGrid.mpr ?_,?_⟩
    · intro i
      by_cases e:i=j
      · subst i;simp;omega
      · simpa [Function.update_of_ne e] using H i
    · simp
  · intro k hk
    have hp:0<k j:=(mem_filter.mp hk).2
    funext i
    by_cases e:i=j
    · subst i;simp;omega
    · simp [Function.update_of_ne e]
  · intro k hk
    funext i
    by_cases e:i=j
    · subst i;simp
    · simp [Function.update_of_ne e]
  · intro k hk
    have H:=mem_filter.mp hk
    have b:=mem_countGrid.mp H.1 j
    have hp:0<k j:=H.2
    have h:(Function.update k j (k j-1)) j<(A j).card:=by simp;omega
    rw [if_pos h]
    congr 2
    funext i
    by_cases e:i=j
    · subst i;simp;omega
    · simp [Function.update_of_ne e]

def multiIncoming (A:ι→Finset α)(β:(ι→ℕ)→ℝ)(j:ι)(k:ι→ℕ):ℝ:=
  if k j<(A j).card then
    β (Function.update k j (k j+1))*((k j:ℝ)+1)/(((∑ i,k i:ℕ):ℝ)+1) else 0

theorem multiGrid_shift_weight (A:ι→Finset α)(β Z:(ι→ℕ)→ℝ)(j:ι):
    (∑ k∈countGrid A,β k*(k j:ℝ)/((∑ i,k i:ℕ):ℝ)*Z (Function.update k j (k j-1)))=
      ∑ k∈countGrid A,multiIncoming A β j k*Z k:=by
  rw [multiGrid_shift A j (fun k=>β k*(k j:ℝ)/((∑ i,k i:ℕ):ℝ)) Z (fun k hk=>by simp [hk])]
  apply sum_congr rfl
  intro k hk
  by_cases h:k j<(A j).card
  · simp only [multiIncoming,h,if_true,Function.update_self,Nat.cast_succ,sum_update_of_mem (mem_univ j)]
    have E:∑ i,k i=k j+∑ i∈univ.erase j,k i:=by
      rw [←sum_erase_add _ _ (mem_univ j)]
      omega
    rw [E];simp only [Nat.cast_add,sdiff_singleton_eq_erase]
    ring
  · simp [multiIncoming,h]

theorem multiGrid_adjoint (A:ι→Finset α)(β w V Y:(ι→ℕ)→ℝ)
    (zeroV:∀ k,(∑ i,k i)=0→V k=0)(zeroY:∀ k,(∑ i,k i)=0→Y k=0)
    (rec:∀ k∈countGrid A,0<∑ i,k i→V k=Y k+
      ∑ j,(k j:ℝ)/((∑ i,k i:ℕ):ℝ)*V (Function.update k j (k j-1)))
    (flow:∀ k∈countGrid A,0<∑ i,k i→β k=w k+∑ j,multiIncoming A β j k):
    (∑ k∈countGrid A,w k*V k)=∑ k∈countGrid A,β k*Y k:=by
  have E:(∑ k∈countGrid A,β k*V k)=
      ∑ k∈countGrid A,(β k*Y k+∑ j,β k*(k j:ℝ)/((∑ i,k i:ℕ):ℝ)*V (Function.update k j (k j-1))):=by
    apply sum_congr rfl
    intro k hk
    by_cases hp:0<∑ i,k i
    · rw [rec k hk hp,mul_add,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      ring
    · have hz:∑ i,k i=0:=by omega
      simp only [zeroV k hz,zeroY k hz,hz,Nat.cast_zero,div_zero,zero_mul,mul_zero,sum_const_zero,add_zero]
  have F:(∑ k∈countGrid A,β k*V k)=
      ∑ k∈countGrid A,(w k*V k+∑ j,multiIncoming A β j k*V k):=by
    apply sum_congr rfl
    intro k hk
    by_cases hp:0<∑ i,k i
    · rw [flow k hk hp,add_mul,sum_mul]
    · have hz:∑ i,k i=0:=by omega
      simp [zeroV k hz]
  rw [sum_add_distrib,sum_comm (s:=countGrid A) (t:=univ)] at E F
  have S:(∑ j,∑ k∈countGrid A,β k*(k j:ℝ)/((∑ i,k i:ℕ):ℝ)*V (Function.update k j (k j-1)))=
    ∑ j,∑ k∈countGrid A,multiIncoming A β j k*V k:=by
    exact sum_congr rfl (fun j _=>multiGrid_shift_weight A β V j)
  linarith only [E,F,S]

theorem multiV_zero {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
    (M:Recurrences F c B U)(muB:F 0≤B)(A:ι→Finset α)(k:ι→ℕ)(hz:∑ i,k i=0):
    multiV M A k=0:=by
  have K:∀ i,k i=0:=by
    intro i
    have H:=single_le_sum (f:=k) (fun j _=>Nat.zero_le (k j)) (mem_univ i)
    omega
  have H:multiV M A k=multiAvg A k (fun _=>0):=by
    unfold multiV
    apply multiAvg_congr
    intro T ht
    have E:blockUnion T=∅:=by
      have A0:∀ i,T i=∅:=fun i=>card_eq_zero.mp ((mem_blockProduct.mp ht i).2.trans (K i))
      ext x;simp [blockUnion,mem_biUnion,A0]
    rw [E,subsetV_empty M muB]
  rw [H,multiAvg_const A k (fun i=>by rw [K i];exact Nat.zero_le _) 0]

theorem multiV_normalized {m n:ℕ}{F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}{U:Finset (Fin m)}
    (M:Recurrences F c B U)(hF:StageShape F)(act:∀ i∈U,B≤F (c i))
    (A:Fin n→Finset (Fin m))(k:Fin n→ℕ)(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (cover:blockUnion A⊆U)(h:∀ i,k i≤(A i).card)(pos:0<∑ i,k i):
    multiV M A k=multiProfileY F c B A k+
      ∑ j,(k j:ℝ)/((∑ i,k i:ℕ):ℝ)*multiV M A (Function.update k j (k j-1)):=by
  have E:=multiV_step M hF act A k dj cover h pos
  have pp:0<((∑ i,k i:ℕ):ℝ):=by exact_mod_cast pos
  simp only [multiProfileY,Nat.ne_of_gt pos,if_false]
  apply (mul_left_cancel₀ pp.ne')
  rw [E,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp only [Nat.cast_sum] at pp
  field_simp [pp.ne'] <;> ring

def multiWX (A:ι→Finset α)(choice:(ι→ℕ)→Bool)(k:ι→ℕ):ℚ:=
  if choice k then multiWeight A k else 0
def multiWY (A:ι→Finset α)(choice:(ι→ℕ)→Bool)(k:ι→ℕ):ℚ:=
  if choice k then 0 else multiWeight A k
def multiIncomingQ (A:ι→Finset α)(β:(ι→ℕ)→ℚ)(j:ι)(k:ι→ℕ):ℚ:=
  if k j<(A j).card then
    β (Function.update k j (k j+1))*((k j:ℚ)+1)/(((∑ i,k i:ℕ):ℚ)+1) else 0

def multiXCell {m n:ℕ}(A:Fin n→Finset (Fin m))(choice:(Fin n→ℕ)→Bool)
    (k:Fin n→ℕ)(i:Fin m):ℚ:=
  multiWX A choice k*(∑ j,if i∈A j then (k j:ℚ)/(A j).card else 0)/((∑ j,k j:ℕ):ℚ)

def multiXCut {m n:ℕ}(A:Fin n→Finset (Fin m))(choice:(Fin n→ℕ)→Bool)(i:Fin m):ℚ:=
  ∑ k∈countGrid A,multiXCell A choice k i

def multiYCut {m n:ℕ}(A:Fin n→Finset (Fin m))(β:(Fin n→ℕ)→ℚ)(i:Fin m):ℚ:=
  ∑ k∈countGrid A,β k*multiRank A k i

theorem multiXCell_eval {m n:ℕ}(A:Fin n→Finset (Fin m))(choice:(Fin n→ℕ)→Bool)
    (k:Fin n→ℕ)(x:Fin m→ℝ):
    (∑ i,(multiXCell A choice k i:ℝ)*x i)=
      (multiWX A choice k:ℝ)*(∑ j,(k j:ℝ)*average x (A j))/((∑ i,k i:ℕ):ℝ):=by
  simp only [multiXCell,Rat.cast_div,Rat.cast_mul,Rat.cast_sum,Rat.cast_natCast,apply_ite (fun x:ℚ=>(x:ℝ)),Rat.cast_zero]
  simp only [div_mul_eq_mul_div,←sum_div,mul_assoc,←mul_sum,sum_mul]
  congr 2
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  simp only [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum,average]
  ring

theorem multiXCut_eval {m n:ℕ}(A:Fin n→Finset (Fin m))(choice:(Fin n→ℕ)→Bool)(x:Fin m→ℝ):
    (∑ i,(multiXCut A choice i:ℝ)*x i)=
      ∑ k∈countGrid A,(multiWX A choice k:ℝ)*(∑ j,(k j:ℝ)*average x (A j))/((∑ i,k i:ℕ):ℝ):=by
  unfold multiXCut
  simp only [Rat.cast_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun k _=>multiXCell_eval A choice k x)

theorem multiYCut_eval {m n:ℕ}(A:Fin n→Finset (Fin m))(β:(Fin n→ℕ)→ℚ)
    (F:ℝ→ℝ)(c:Fin m→NNReal)(B:ℝ)
    (order:∀ a b,a<b→∀ i∈A a,∀ j∈A b,i≤j)(sort:Antitone c):
    (∑ i,(multiYCut A β i:ℝ)*surplus F B (c i))=
      ∑ k∈countGrid A,(β k:ℝ)*multiProfileY F c B A k:=by
  unfold multiYCut
  simp only [Rat.cast_sum,Rat.cast_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [multiProfile_rank F c B A k (mem_countGrid.mp hk) order sort,mul_sum]
  exact sum_congr rfl (fun i _=>by ring)

/-- Every multiblock count-partition cut is a valid linear certificate for
the total clipped gap, with the exact adjoint weights. -/
theorem multi_count_cut_bound {m n:ℕ}{F:ℝ→ℝ}{c:Fin m→NNReal}{B:ℝ}
    (M:Recurrences F c B univ)(hF:StageShape F)(muB:F 0≤B)
    (act:∀ i:Fin m,B≤F (c i))(sort:Antitone c)
    (A:Fin n→Finset (Fin m))(dj:Pairwise (fun i j=>Disjoint (A i) (A j)))
    (cover:blockUnion A=univ)(ane:∀ i,(A i).Nonempty)
    (order:∀ a b,a<b→∀ i∈A a,∀ j∈A b,i≤j)
    (choice:(Fin n→ℕ)→Bool)(β:(Fin n→ℕ)→ℚ)
    (flow:∀ k∈countGrid A,0<∑ i,k i→β k=multiWY A choice k+∑ j,multiIncomingQ A β j k):
    (∑ r∈range m,subsetAvg univ (r+1) (subsetG M))≤
      (∑ i:Fin m,(multiXCut A choice i:ℝ)*deficit F B (c i))+
      (∑ i:Fin m,(multiYCut A β i:ℝ)*surplus F B (c i)):=by
  have S:=total_multiAvg A dj (subsetG M)
  rw [cover,card_univ,Fintype.card_fin] at S
  change _=∑ k∈countGrid A,(multiWeight A k:ℝ)*multiG M A k at S
  rw [S,multiXCut_eval,multiYCut_eval A β F c B order sort]
  let V:=multiV M A
  let Y:=multiProfileY F c B A
  let W(k:Fin n→ℕ):ℝ:=(multiWY A choice k:ℝ)
  let X(k:Fin n→ℕ):ℝ:=(multiWX A choice k:ℝ)*(∑ j,(k j:ℝ)*xAvg F B c (A j))/((∑ i,k i:ℕ):ℝ)
  have H:(∑ k∈countGrid A,(multiWeight A k:ℝ)*multiG M A k)≤
      ∑ k∈countGrid A,(X k+W k*V k):=by
    apply sum_le_sum
    intro k hk
    have wn:0≤(multiWeight A k:ℝ):=by exact_mod_cast multiWeight_nonneg A k
    by_cases hz:∑ i,k i=0
    · have hW:multiWeight A k=0:=by unfold multiWeight;rw [if_pos hz]
      cases ch:choice k <;> simp [multiWX,multiWY,hW,X,W,ch]
    · by_cases ch:choice k=true
      · have K:=multiG_le_x M hF muB (fun i _=>act i) A k dj (subset_univ _) ane (mem_countGrid.mp hk) (by omega)
        simp only [X,W,V,multiWX,multiWY,ch,if_true,Rat.cast_zero,zero_mul,add_zero]
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left K wn
      · have K:=multiG_le_V M A k
        have cf:choice k=false:=Bool.eq_false_of_not_eq_true ch
        simp [X,W,V,multiWX,multiWY,cf]
        exact mul_le_mul_of_nonneg_left K wn
  have adj:=multiGrid_adjoint A (fun k=>(β k:ℝ)) W V Y
    (fun k hz=>multiV_zero M muB A k hz) (fun k hz=>by simp [Y,multiProfileY,hz])
    (fun k hk pos=>multiV_normalized M hF (fun i _=>act i) A k dj (subset_univ _) (mem_countGrid.mp hk) pos)
    (by intro k hk pos
        have H:=congrArg (fun q:ℚ=>(q:ℝ)) (flow k hk pos)
        simp only [Rat.cast_add,Rat.cast_sum] at H
        change (β k:ℝ)=_ at H
        simpa [W,multiIncomingQ,multiIncoming,apply_ite (fun x:ℚ=>(x:ℝ)),Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_natCast] using H)
  rw [sum_add_distrib,adj] at H
  exact H

#print axioms multi_count_cut_bound
#print axioms multiGrid_adjoint
#print axioms total_multiAvg
#print axioms multiProfile_rank
#print axioms multiAvg_union_erase
#print axioms multiV_step
#print axioms multiG_le_x
#print axioms multiAvg_coordinate_fun
#print axioms blockUnion_erase_coordinate
#print axioms multiAvg_delete_coordinate
#print axioms multiAvg_coordinate
#print axioms multiAvg_const
#print axioms sum_blockProduct_coordinate
#print axioms blockProduct_union_bij
#print axioms sum_split_multi

end
end StrongAverage
end HeterogeneousSure
end OrderValue
