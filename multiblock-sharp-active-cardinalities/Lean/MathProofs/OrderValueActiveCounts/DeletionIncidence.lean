import MathProofs.OrderValueActiveCounts.ActiveSubset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

/-- Count a size-(r+1) subset with a marked deleted label either by the
original subset or its deletion and the reinserted label. -/
theorem sum_delete_incidence_weighted (U:Finset α)(r:ℕ)(f:Finset α→α→ℝ):
    (∑ S ∈ U.powersetCard (r+1),∑ i∈S,f (S.erase i) i)=
    ∑ T ∈ U.powersetCard r,∑ i∈U\T,f T i:=by
  rw [Finset.sum_sigma']
  have E:(∑ p ∈ (U.powersetCard (r+1)).sigma (fun S=>S),f (p.1.erase p.2) p.2)=
      ∑ p ∈ (U.powersetCard r).sigma (fun T=>U\T),f p.1 p.2:=by
    refine Finset.sum_bij' (fun p _=>⟨p.1.erase p.2,p.2⟩) (fun p _=>⟨insert p.2 p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hS,hi⟩:=mem_sigma.mp hp
      obtain ⟨hs,hc⟩:=mem_powersetCard.mp hS
      change p.2∈p.1 at hi
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,by change #(p.1.erase p.2)=r; rw [card_erase_of_mem hi,hc];omega⟩,
        mem_sdiff.mpr ⟨hs hi,notMem_erase _ _⟩⟩
    · intro p hp
      obtain ⟨hT,hi⟩:=mem_sigma.mp hp
      obtain ⟨ht,hc⟩:=mem_powersetCard.mp hT
      obtain ⟨hiU,hiT⟩:=mem_sdiff.mp hi
      exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hiU,ht⟩,by rw [card_insert_of_notMem hiT,hc]⟩,mem_insert_self _ _⟩
    · rintro ⟨S,i⟩ hp
      have hi: i∈S:=(mem_sigma.mp hp).2
      simp only [insert_erase hi]
    · rintro ⟨T,i⟩ hp
      have hi:i∉T:=(mem_sdiff.mp (mem_sigma.mp hp).2).2
      simp [hi]
    · intros
      rfl
  rw [E,Finset.sum_sigma]

theorem sum_delete_incidence (U:Finset α)(r:ℕ)(f:Finset α→ℝ):
    (∑ S ∈ U.powersetCard (r+1),∑ i∈S,f (S.erase i))=
    ((U.card-r:ℕ):ℝ)*∑ T ∈ U.powersetCard r,f T:=by
  rw [show (∑ S ∈ U.powersetCard (r+1),∑ i∈S,f (S.erase i))=∑ T ∈ U.powersetCard r,∑ i∈U\T,f T from sum_delete_incidence_weighted U r (fun T _=>f T)]
  calc
    _=∑ T∈U.powersetCard r, ((U.card-r:ℕ):ℝ)*f T:=by
      apply sum_congr rfl
      intro T hT
      obtain ⟨hs,hc⟩:=mem_powersetCard.mp hT
      simp [card_sdiff hs,hc,nsmul_eq_mul]
    _=_:=by rw [mul_sum]

#print axioms sum_delete_incidence
end
end HeterogeneousSure
end OrderValue
