import MathProofs.OrderValueActiveCounts.ActiveSubset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Powerset
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/-- Count a nonempty subset by its least-ranked label, which is one of
its greatest sure payoffs in descending enumeration. -/
theorem sum_rank_max {n:ℕ}(c:Fin n→NNReal)(sort:Antitone c)(F:ℝ→ℝ)(B:ℝ)(r:ℕ):
    (∑ T∈(univ:Finset (Fin n)).powersetCard (r+1),(F (top c T)-B))=
    ∑ i:Fin n, ((n-1-i.val).choose r:ℝ)*surplus F B (c i):=by
  let A:Finset (Finset (Fin n)):=(univ:Finset (Fin n)).powersetCard (r+1)
  let Q:Finset (Σ _ : Fin n,Finset (Fin n)):=univ.sigma (fun i=> (Ioi i).powersetCard r)
  have ne(T:Finset (Fin n))(ht:T∈A):T.Nonempty:=card_pos.mp (by have E:=(mem_powersetCard.mp ht).2;omega)
  let toPair(T:Finset (Fin n))(ht:T∈A):Σ _ : Fin n,Finset (Fin n):=⟨T.min' (ne T ht),T.erase (T.min' (ne T ht))⟩
  let fromPair(p:Σ _ : Fin n,Finset (Fin n))(_:p∈Q):Finset (Fin n):=insert p.1 p.2
  have E:(∑ T∈A,(F (top c T)-B))=∑ p∈Q,surplus F B (c p.1):=by
    refine sum_bij' (f:=fun T=>F (top c T)-B) (g:=fun p=>surplus F B (c p.1)) toPair fromPair ?_ ?_ ?_ ?_ ?_
    · intro T ht
      have K:=min'_mem T (ne T ht)
      refine mem_sigma.mpr ⟨mem_univ _,mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro j hj
        change j∈T.erase (T.min' (ne T ht)) at hj
        exact mem_Ioi.mpr (min'_lt_of_mem_erase_min' T (ne T ht) hj)
      · change (T.erase (T.min' (ne T ht))).card=r
        rw [card_erase_of_mem K,(mem_powersetCard.mp ht).2]
        omega
    · intro p hp
      have ht:=mem_powersetCard.mp (mem_sigma.mp hp).2
      have hi:p.1∉p.2:=by
        intro h
        have J:=mem_Ioi.mp (ht.1 h)
        exact (lt_irrefl _ J)
      change insert p.1 p.2∈A
      exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem hi,ht.2]⟩
    · intro T ht
      change insert (T.min' (ne T ht)) (T.erase (T.min' (ne T ht)))=T
      exact insert_erase (min'_mem T (ne T ht))
    · intro p hp
      have ht:=mem_powersetCard.mp (mem_sigma.mp hp).2
      have hi:p.1∉p.2:=by
        intro h
        exact (lt_irrefl _ (mem_Ioi.mp (ht.1 h)))
      have E:(insert p.1 p.2).min' (insert_nonempty _ _)=p.1:=by
        apply (min'_eq_iff _ _ _).mpr
        refine ⟨mem_insert_self _ _,?_⟩
        intro j hj
        rcases mem_insert.mp hj with h|h
        · rw [h]
        · exact (mem_Ioi.mp (ht.1 h)).le
      change (⟨(insert p.1 p.2).min' (insert_nonempty _ _),(insert p.1 p.2).erase ((insert p.1 p.2).min' (insert_nonempty _ _))⟩:Σ _ : Fin n,Finset (Fin n))=p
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
  change (∑ T∈A,(F (top c T)-B))=_
  rw [E]
  unfold Q
  rw [sum_sigma]
  apply sum_congr rfl
  intro i hi
  simp [card_powersetCard,Fin.card_Ioi,nsmul_eq_mul]

#print axioms sum_rank_max
end
end HeterogeneousSure
end OrderValue
