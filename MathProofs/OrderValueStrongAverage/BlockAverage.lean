import MathProofs.OrderValueStrongAverage.Model
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

/-- Classify a subset of a disjoint union by its intersection with each block. -/
theorem sum_split_card (A B:Finset α)(disj:Disjoint A B)(r:ℕ)(f:Finset α→ℝ):
    (∑ S∈(A∪B).powersetCard r,f S)=
      ∑ a∈range (r+1),∑ T∈A.powersetCard a,∑ V∈B.powersetCard (r-a),f (T∪V):=by
  classical
  let Q:Finset (Σ _ : ℕ, Finset α × Finset α):=
    (range (r+1)).sigma (fun a=>(A.powersetCard a) ×ˢ (B.powersetCard (r-a)))
  have split (S:Finset α)(h:S⊆A∪B):(S∩A)∪(S∩B)=S:=by
    ext x; constructor
    · intro hx;rcases mem_union.mp hx with h|h <;> exact (mem_inter.mp h).1
    · intro hx
      rcases mem_union.mp (h hx) with ha|hb
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,ha⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx,hb⟩)
  have discr (S:Finset α):Disjoint (S∩A) (S∩B):=disj.mono inter_subset_right inter_subset_right
  have E:(∑ S∈(A∪B).powersetCard r,f S)=∑ p∈Q,f (p.2.1∪p.2.2):=by
    refine sum_bij' (fun S _=>⟨(S∩A).card,(S∩A,S∩B)⟩) (fun p _=>p.2.1∪p.2.2) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hs,hc⟩:=mem_powersetCard.mp hS
      have K: (S∩A).card+(S∩B).card=r:=by rw [←card_union_of_disjoint (discr S),split S hs,hc]
      have ha:(S∩A).card∈range (r+1):=mem_range.mpr (by omega)
      have hb:S∩B∈B.powersetCard (r-(S∩A).card):=mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩
      change (⟨(S∩A).card,(S∩A,S∩B)⟩ : Σ _ : ℕ, Finset α × Finset α)∈Q
      exact mem_sigma.mpr ⟨ha,mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩,hb⟩⟩
    · intro p hp
      obtain ⟨ha,hp⟩:=mem_sigma.mp hp
      obtain ⟨hT,hV⟩:=mem_product.mp hp
      obtain ⟨ht,ct⟩:=mem_powersetCard.mp hT
      obtain ⟨hv,cv⟩:=mem_powersetCard.mp hV
      have K:=mem_range.mp ha
      apply mem_powersetCard.mpr
      refine ⟨union_subset_union ht hv,?_⟩
      rw [card_union_of_disjoint (disj.mono ht hv),ct,cv]
      omega
    · intro S hs
      exact split S (mem_powersetCard.mp hs).1
    · rintro ⟨a,T,V⟩ hp
      obtain ⟨ht,hv⟩:=mem_product.mp (mem_sigma.mp hp).2
      obtain ⟨ht,ct⟩:=mem_powersetCard.mp ht
      obtain ⟨hv,cv⟩:=mem_powersetCard.mp hv
      have hTA:(T∪V)∩A=T:=by
        ext x
        constructor
        · intro hx
          obtain ⟨hu,ha⟩:=mem_inter.mp hx
          rcases mem_union.mp hu with h|h
          · exact h
          · exact False.elim (disjoint_left.mp disj ha (hv h))
        · intro hx;exact mem_inter.mpr ⟨mem_union_left _ hx,ht hx⟩
      have hVB:(T∪V)∩B=V:=by
        ext x
        constructor
        · intro hx
          obtain ⟨hu,hb⟩:=mem_inter.mp hx
          rcases mem_union.mp hu with h|h
          · exact False.elim (disjoint_left.mp disj (ht h) hb)
          · exact h
        · intro hx;exact mem_inter.mpr ⟨mem_union_right _ hx,hv hx⟩
      simp only [hTA,hVB,ct]
    · intro S hs
      rw [split S (mem_powersetCard.mp hs).1]
  rw [E]
  unfold Q
  rw [sum_sigma]
  apply sum_congr rfl
  intro a ha
  rw [sum_product]

/-- The deletion sum averaged over size r+1 equals r+1 times the
average over size r. -/
theorem subsetAvg_delete_sum (A:Finset α)(r:ℕ)(hr:r+1≤A.card)(f:Finset α→ℝ):
    subsetAvg A (r+1) (fun S=>∑ i∈S,f (S.erase i))=
      ((r:ℝ)+1)*subsetAvg A r f:=by
  unfold subsetAvg
  rw [sum_delete_incidence]
  let a:ℝ:=A.card.choose (r+1)
  let b:ℝ:=A.card.choose r
  let d:ℝ:=((A.card-r:ℕ):ℝ)
  have ap:0<a:=by dsimp [a];exact_mod_cast Nat.choose_pos hr
  have bp:0<b:=by dsimp [b];exact_mod_cast Nat.choose_pos (show r≤A.card by omega)
  have eq:a*((r:ℝ)+1)=b*d:=by
    dsimp [a,b,d]
    exact_mod_cast Nat.choose_succ_right_eq A.card r
  change d*(∑ T∈A.powersetCard r,f T)/a=((r:ℝ)+1)*((∑ T∈A.powersetCard r,f T)/b)
  field_simp
  linear_combination -(∑ T∈A.powersetCard r,f T)*eq

#print axioms sum_split_card
#print axioms subsetAvg_delete_sum
end
end StrongAverage
end HeterogeneousSure
end OrderValue
