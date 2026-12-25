import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerRepresentation
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- Every layer has at least as many low labels as a designated zero
group, and at most as many low labels as the complement of a designated
maximal group. This remains true at each step of the peeling induction. -/
theorem top_layer_mixture_bounded (U L H:Finset α)(y:α→NNReal)
    (LU:L⊆U)(HU:H⊆U)(zero:∀ i∈L,y i=0)(high:∀ i∈H,∀ j∈U,y j≤y i):
    ∃ k:ℕ,∃ d:Fin k→ℝ,∃ l:Fin k→ℕ,
      (∀ i,0≤d i) ∧ (∀ i,l i<U.card) ∧
      (∀ i,L.card≤l i ∧ l i+H.card≤U.card) ∧
      ∀ r≤U.card,subsetAvg U r (top y)=∑ i,d i*(1-noHitLow (l i) U.card r):=by
  generalize E:(positiveLevels U y).card=k
  induction k using Nat.strong_induction_on generalizing y with
  | h k ih=>
    by_cases h:(positiveLevels U y).Nonempty
    · let a:NNReal:=(positiveLevels U y).min' h
      let z:α→NNReal:=fun i=>y i-a
      have C:(positiveLevels U z).card<k:=by rw [←E];exact peel_levels_lt U y h
      have zeroZ:∀ i∈L,z i=0:=by
        intro i hi
        simp [z,zero i hi]
      have highZ:∀ i∈H,∀ j∈U,z j≤z i:=by
        intro i hi j hj
        exact tsub_le_tsub_right (high i hi j hj) a
      obtain ⟨n,d,l,d0,lm,lb,E'⟩:=ih _ C z zeroZ highZ rfl
      let l0:=groupCount (fun i=>¬0<y i) U
      have llt:l0<U.card:=by
        have ha:a∈positiveLevels U y:=min'_mem _ _
        obtain ⟨j,hj,hja⟩:=mem_image.mp (mem_filter.mp ha).1
        have jp:0<y j:=by rw [hja];exact (mem_filter.mp ha).2
        have P:0<groupCount (fun i=>0<y i) U:=by unfold groupCount;exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,jp⟩⟩
        have J:=groupCount_add (fun i=>0<y i) U
        change groupCount (fun i=>0<y i) U+l0=U.card at J
        omega
      have L0:L.card≤l0:=by
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨LU hi,by simp [zero i hi]⟩
      have H0:l0+H.card≤U.card:=by
        have K:H⊆U.filter (fun i=>0<y i):=by
          intro i hi
          have ha:a∈positiveLevels U y:=min'_mem _ _
          obtain ⟨j,hj,hja⟩:=mem_image.mp (mem_filter.mp ha).1
          have jp:0<y j:=by rw [hja];exact (mem_filter.mp ha).2
          exact mem_filter.mpr ⟨HU hi,jp.trans_le (high i hi j hj)⟩
        have J:=groupCount_add (fun i=>0<y i) U
        change (U.filter (fun i=>0<y i)).card+l0=U.card at J
        have Hc:=card_le_card K
        omega
      refine ⟨n+1,Fin.cons (a:ℝ) d,Fin.cons l0 l,?_,?_,?_,?_⟩
      · intro i
        refine Fin.cases (by simp) (fun j=>by simpa using d0 j) i
      · intro i
        refine Fin.cases (by simpa using llt) (fun j=>by simpa using lm j) i
      · intro i
        refine Fin.cases (by simpa using And.intro L0 H0) (fun j=>by simpa using lb j) i
      · intro r hr
        have V:subsetAvg U r (top y)=subsetAvg U r (fun T=>top z T+(a:ℝ)*(1-groupMiss (fun i=>0<y i) T)):=by
          apply subsetAvg_congr
          intro T ht
          exact peel_pointwise U T y h (mem_powersetCard.mp ht).1
        rw [V,subsetAvg_add,subsetAvg_mul,subsetAvg_sub,subsetAvg_const U r hr,miss_count_average,E' r hr,Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        change _+(a:ℝ)*(1-noHitLow l0 U.card r)=(a:ℝ)*(1-noHitLow l0 U.card r)+_
        ring
    · have H0:∀ i∈U,y i=0:=by
        intro i hi
        by_contra hn
        have P:0<y i:=pos_iff_ne_zero.mpr hn
        exact h ⟨y i,mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,P⟩⟩
      refine ⟨0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_⟩
      intro r hr
      have Q:subsetAvg U r (top y)=subsetAvg U r (fun _=>0):=by
        apply subsetAvg_congr;intro T ht
        apply le_antisymm _ (top_nonneg _ _)
        apply top_le _ (by norm_num)
        intro i hi
        rw [H0 i ((mem_powersetCard.mp ht).1 hi)];norm_num
      rw [Q,subsetAvg_const U r hr];simp

#print axioms top_layer_mixture_bounded
end
end HeterogeneousSure
end OrderValue
