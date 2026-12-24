import MathProofs.OrderValueStrongAverage.BlockRecurrences
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section

/-- Rank-max identity over an arbitrary block of labels. -/
theorem sum_rank_max_partial {m:ℕ}(A:Finset (Fin m))(c:Fin m→NNReal)
    (sort:Antitone c)(F:ℝ→ℝ)(B:ℝ)(r:ℕ):
    (∑ T∈A.powersetCard (r+1),(F (top c T)-B))=
    ∑ i∈A, (((A.filter (i<·)).card.choose r):ℝ)*surplus F B (c i):=by
  let Q:Finset (Σ _ : Fin m,Finset (Fin m)):=A.sigma (fun i=> (A.filter (i<·)).powersetCard r)
  have ne(T:Finset (Fin m))(ht:T∈A.powersetCard (r+1)):T.Nonempty:=card_pos.mp (by have E:=(mem_powersetCard.mp ht).2;omega)
  let toPair(T:Finset (Fin m))(ht:T∈A.powersetCard (r+1)):Σ _ : Fin m,Finset (Fin m):=⟨T.min' (ne T ht),T.erase (T.min' (ne T ht))⟩
  let fromPair(p:Σ _ : Fin m,Finset (Fin m))(_:p∈Q):Finset (Fin m):=insert p.1 p.2
  have E:(∑ T∈A.powersetCard (r+1),(F (top c T)-B))=∑ p∈Q,surplus F B (c p.1):=by
    refine sum_bij' (f:=fun T=>F (top c T)-B) (g:=fun p=>surplus F B (c p.1)) toPair fromPair ?_ ?_ ?_ ?_ ?_
    · intro T ht
      have K:=min'_mem T (ne T ht)
      refine mem_sigma.mpr ⟨(mem_powersetCard.mp ht).1 K,mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro j hj
        change j∈T.erase (T.min' (ne T ht)) at hj
        exact mem_filter.mpr ⟨(mem_powersetCard.mp ht).1 (mem_of_mem_erase hj),min'_lt_of_mem_erase_min' T (ne T ht) hj⟩
      · change (T.erase (T.min' (ne T ht))).card=r
        rw [card_erase_of_mem K,(mem_powersetCard.mp ht).2]
        omega
    · intro p hp
      have ht:=mem_powersetCard.mp (mem_sigma.mp hp).2
      have hi:p.1∉p.2:=by
        intro h
        exact (lt_irrefl _ (mem_filter.mp (ht.1 h)).2)
      change insert p.1 p.2∈A.powersetCard (r+1)
      exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨(mem_sigma.mp hp).1,fun j hj=>(mem_filter.mp (ht.1 hj)).1⟩,by rw [card_insert_of_notMem hi,ht.2]⟩
    · intro T ht
      change insert (T.min' (ne T ht)) (T.erase (T.min' (ne T ht)))=T
      exact insert_erase (min'_mem T (ne T ht))
    · intro p hp
      have ht:=mem_powersetCard.mp (mem_sigma.mp hp).2
      have hi:p.1∉p.2:=by
        intro h
        exact (lt_irrefl _ (mem_filter.mp (ht.1 h)).2)
      have E:(insert p.1 p.2).min' (insert_nonempty _ _)=p.1:=by
        apply (min'_eq_iff _ _ _).mpr
        refine ⟨mem_insert_self _ _,?_⟩
        intro j hj
        rcases mem_insert.mp hj with h|h
        · rw [h]
        · exact (mem_filter.mp (ht.1 h)).2.le
      change (⟨(insert p.1 p.2).min' (insert_nonempty _ _),(insert p.1 p.2).erase ((insert p.1 p.2).min' (insert_nonempty _ _))⟩:Σ _ : Fin m,Finset (Fin m))=p
      rw [E]
      simp [hi]
    · intro T ht
      let i:=T.min' (ne T ht)
      have K:top c T=(c i:ℝ):=by
        apply le_antisymm
        · apply top_le c (NNReal.coe_nonneg _)
          intro j hj
          exact_mod_cast sort (min'_le _ _ hj)
        · exact le_top c (min'_mem _ _)
      change F (top c T)-B=surplus F B (c i)
      rw [K];rfl
  rw [E]
  unfold Q
  rw [sum_sigma]
  apply sum_congr rfl
  intro i hi
  simp [card_powersetCard,nsmul_eq_mul]

def maxCoeff {m:ℕ}(A:Finset (Fin m))(r:ℕ)(i:Fin m):ℚ:=
  if i∈A then (Nat.fast_choose ((A.filter (i<·)).card) (r-1):ℚ)/(Nat.fast_choose A.card r:ℚ) else 0

theorem avg_rank_max_partial {m:ℕ}(A:Finset (Fin m))(c:Fin m→NNReal)
    (sort:Antitone c)(F:ℝ→ℝ)(B:ℝ)(r:ℕ)(rp:0<r):
    subsetAvg A r (fun T=>F (top c T)-B)=
      ∑ i:Fin m,(maxCoeff A r i:ℝ)*surplus F B (c i):=by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rp)
  unfold subsetAvg
  rw [sum_rank_max_partial A c sort F B t,sum_div]
  simp only [maxCoeff,apply_ite (fun x:ℚ=>(x:ℝ)),Rat.cast_zero,ite_mul,zero_mul,←sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl
  intro i hi
  simp [←Nat.choose_eq_fast_choose]
  ring

def profileY {m:ℕ}(F:ℝ→ℝ)(c:Fin m→NNReal)(B:ℝ)(A C:Finset (Fin m))(a b:ℕ):ℝ:=
  if a+b=0 then 0 else blockY F c B A C a b

def blockMaxCoeff {m:ℕ}(A C:Finset (Fin m))(a b:ℕ)(i:Fin m):ℚ:=
  if a=0 then if b=0 then 0 else maxCoeff C b i else maxCoeff A a i

theorem profileY_rank {m:ℕ}(F:ℝ→ℝ)(c:Fin m→NNReal)(B:ℝ)(A C:Finset (Fin m))
    (haC:∀ i∈A,∀ j∈C,j≥i)(sort:Antitone c)(a b:ℕ)(ha:a≤A.card)(hb:b≤C.card):
    profileY F c B A C a b=
      ∑ i:Fin m,(blockMaxCoeff A C a b i:ℝ)*surplus F B (c i):=by
  by_cases az:a=0
  · subst a
    by_cases bz:b=0
    · simp [profileY,blockMaxCoeff,bz]
    · have hp:0<b:=Nat.pos_of_ne_zero bz
      simp only [profileY,zero_add,bz,if_false,blockY,pairAvg,subsetAvg_zero,empty_union,blockMaxCoeff,if_true]
      exact avg_rank_max_partial C c sort F B b hp
  · have ap:0<a:=Nat.pos_of_ne_zero az
    have H:=pairAvg_congr A C a b (fun S T=>F (top c (S∪T))-B) (fun S _=>F (top c S)-B) (by
      intro S hs T ht
      obtain ⟨ss,cs⟩:=mem_powersetCard.mp hs
      have tt: T⊆C:=(mem_powersetCard.mp ht).1
      have sn:S.Nonempty:=card_pos.mp (by omega)
      obtain ⟨i,hi⟩:=sn
      have e:top c (S∪T)=top c S:=by
        apply le_antisymm _ (top_mono c (subset_union_left))
        apply top_le c (NNReal.coe_nonneg _)
        intro j hj
        rcases mem_union.mp hj with hj|hj
        · exact le_top c hj
        · exact (show (c j:ℝ)≤c i from by exact_mod_cast sort (haC i (ss hi) j (tt hj))).trans (le_top c hi)
      change F (top c (S∪T))-B=F (top c S)-B
      rw [e])
    have e:a+b≠0:=by omega
    simp only [profileY,e,if_false,blockY,blockMaxCoeff,az]
    rw [H,pairAvg_left A C a b hb,avg_rank_max_partial A c sort F B a ap]

#print axioms profileY_rank
end
end StrongAverage
end HeterogeneousSure
end OrderValue
