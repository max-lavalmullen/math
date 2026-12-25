import MathProofs.OrderValueActiveSecondOrder.FourthOrderLayerJensen
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

def positiveLevels (U:Finset α)(y:α→NNReal):Finset NNReal:=(U.image y).filter (fun z=>0<z)

/-- Peeling the minimum positive height removes exactly one level from
the finite positive support, preserving all other level spacings. -/
theorem peel_levels_lt (U:Finset α)(y:α→NNReal)(h:(positiveLevels U y).Nonempty):
    let a:NNReal:=(positiveLevels U y).min' h
    let z:α→NNReal:=fun i=>y i-a
    (positiveLevels U z).card<(positiveLevels U y).card:=by
  dsimp only
  let S:=positiveLevels U y
  let a:=S.min' h
  let z:α→NNReal:=fun i=>y i-a
  have ha:a∈S:=min'_mem _ _
  have sub:(positiveLevels U z).image (fun x=>x+a)⊆S.erase a:=by
    intro x hx
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hx
    unfold positiveLevels at hv
    obtain ⟨hv,hvp⟩:=mem_filter.mp hv
    obtain ⟨i,hi,iv⟩:=mem_image.mp hv
    have I:a<y i:=by
      have P:0<z i:=by rwa [iv]
      dsimp [z] at P
      exact tsub_pos_iff_lt.mp P
    have E:v+a=y i:=by rw [←iv];dsimp [z];exact tsub_add_cancel_of_le I.le
    rw [E]
    apply mem_erase.mpr
    refine ⟨I.ne',?_⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,(mem_filter.mp ha).2.trans I⟩
  have C:((positiveLevels U z).image (fun x=>x+a)).card=(positiveLevels U z).card:=card_image_of_injective _ (fun x y H=>add_right_cancel H)
  have D:=card_le_card sub
  rw [C,card_erase_of_mem ha] at D
  change (positiveLevels U z).card<S.card
  have Spos:0<S.card:=card_pos.mpr h
  omega

theorem peel_pointwise (U T:Finset α)(y:α→NNReal)(h:(positiveLevels U y).Nonempty)(sub:T⊆U):
    let a:NNReal:=(positiveLevels U y).min' h
    let z:α→NNReal:=fun i=>y i-a
    top y T=top z T+(a:ℝ)*(1-groupMiss (fun i=>0<y i) T):=by
  dsimp only
  let S:=positiveLevels U y
  let a:=S.min' h
  let z:α→NNReal:=fun i=>y i-a
  have ha:a∈S:=min'_mem _ _
  have ap:0<a:=(mem_filter.mp ha).2
  have lower(i:α)(hi:i∈T)(pos:0<y i):a≤y i:=min'_le _ _ (mem_filter.mpr ⟨mem_image.mpr ⟨i,sub hi,rfl⟩,pos⟩)
  by_cases ne:T.Nonempty
  · obtain ⟨i,hi,H⟩:=exists_max_image T y ne
    have M:top y T=(y i:ℝ):=le_antisymm (top_le y (by positivity) (fun j hj=>by exact_mod_cast H j hj)) (le_top y hi)
    have N:top z T=(z i:ℝ):=le_antisymm (top_le z (by positivity) (fun j hj=>by exact_mod_cast tsub_le_tsub_right (H j hj) a)) (le_top z hi)
    rw [M,N]
    by_cases I:0<y i
    · have C:groupCount (fun i=>0<y i) T≠0:=by
        unfold groupCount
        exact (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,I⟩⟩).ne'
      rw [groupMiss,if_neg C]
      have E:(z i:ℝ)=(y i:ℝ)-a:=by dsimp [z];rw [NNReal.coe_sub (lower i hi I)]
      rw [E];ring
    · have Z:y i=0:=le_antisymm (le_of_not_gt I) (zero_le _)
      have C:groupCount (fun i=>0<y i) T=0:=by
        unfold groupCount;apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have J:=mem_filter.mp hj
        have P:=H j J.1
        rw [Z] at P;exact (not_lt_of_ge P J.2)
      rw [groupMiss,if_pos C,Z]
      simp [z,Z]
  · have E:T=∅:=not_nonempty_iff_eq_empty.mp ne
    rw [E,top_empty,top_empty]
    simp [groupMiss,groupCount]

/-- Every expected subset maximum is a nonnegative layer mixture of
finite-population hit probabilities, with the same weights at all ranks. -/
theorem top_layer_mixture (U:Finset α)(y:α→NNReal):
    ∃ k:ℕ,∃ d:Fin k→ℝ,∃ l:Fin k→ℕ,
      (∀ i,0≤d i) ∧ (∀ i,l i<U.card) ∧
      ∀ r≤U.card,subsetAvg U r (top y)=∑ i,d i*(1-noHitLow (l i) U.card r):=by
  generalize E:(positiveLevels U y).card=k
  induction k using Nat.strong_induction_on generalizing y with
  | h k ih=>
    by_cases h:(positiveLevels U y).Nonempty
    · let a:NNReal:=(positiveLevels U y).min' h
      let z:α→NNReal:=fun i=>y i-a
      have C:(positiveLevels U z).card<k:=by rw [←E];exact peel_levels_lt U y h
      obtain ⟨n,d,l,d0,lm,H⟩:=ih _ C z rfl
      let l0:=groupCount (fun i=>¬0<y i) U
      have llt:l0<U.card:=by
        have ha:a∈positiveLevels U y:=min'_mem _ _
        obtain ⟨j,hj,hja⟩:=mem_image.mp (mem_filter.mp ha).1
        have jp:0<y j:=by rw [hja];exact (mem_filter.mp ha).2
        have P:0<groupCount (fun i=>0<y i) U:=by unfold groupCount;exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,jp⟩⟩
        have J:=groupCount_add (fun i=>0<y i) U
        change groupCount (fun i=>0<y i) U+l0=U.card at J
        omega
      refine ⟨n+1,Fin.cons (a:ℝ) d,Fin.cons l0 l,?_,?_,?_⟩
      · intro i
        refine Fin.cases (by simp) (fun j=>by simpa using d0 j) i
      · intro i
        refine Fin.cases (by simpa using llt) (fun j=>by simpa using lm j) i
      · intro r hr
        have V:subsetAvg U r (top y)=subsetAvg U r (fun T=>top z T+(a:ℝ)*(1-groupMiss (fun i=>0<y i) T)):=by
          apply subsetAvg_congr
          intro T ht
          exact peel_pointwise U T y h (mem_powersetCard.mp ht).1
        rw [V,subsetAvg_add,subsetAvg_mul,subsetAvg_sub,subsetAvg_const U r hr,miss_count_average,H r hr,Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        change _+(a:ℝ)*(1-noHitLow l0 U.card r)=(a:ℝ)*(1-noHitLow l0 U.card r)+_
        ring
    · have H0:∀ i∈U,y i=0:=by
        intro i hi
        by_contra hn
        have P:0<y i:=pos_iff_ne_zero.mpr hn
        exact h ⟨y i,mem_filter.mpr ⟨mem_image.mpr ⟨i,hi,rfl⟩,P⟩⟩
      refine ⟨0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_⟩
      intro r hr
      have Q:subsetAvg U r (top y)=subsetAvg U r (fun _=>0):=by
        apply subsetAvg_congr;intro T ht
        apply le_antisymm _ (top_nonneg _ _)
        apply top_le _ (by norm_num)
        intro i hi
        rw [H0 i ((mem_powersetCard.mp ht).1 hi)];norm_num
      rw [Q,subsetAvg_const U r hr];simp

theorem top_rank_one_mean (U:Finset α)(y:α→NNReal):
    subsetAvg U 1 (top y)=average (fun i=>(y i:ℝ)) U:=by
  unfold subsetAvg average
  rw [powersetCard_one,sum_map,Nat.choose_one_right]
  simp [top_singleton]

/-- The expected early maximum of any finite nonnegative population is
bounded by a Jensen curve using its own late maximum and mean. The
error is of quadratic order in both sampling ratios. -/
theorem arbitrary_top_rank_ratio (U:Finset α)(y:α→NNReal)(t j n:ℕ)
    (tm:t≤U.card)(jm:j<U.card)(nt:2*n≤t)(np:0<n)
    (Pp:0<subsetAvg U t (top y)):
    let P:=subsetAvg U t (top y)
    let Y:=average (fun i=>(y i:ℝ)) U
    subsetAvg U j (top y)≤P*(iidHit (Y/P) j+(j:ℝ)*((j:ℝ)-1)/(2*(n:ℝ)^2)+(j:ℝ)^2/((U.card:ℝ)-(j:ℝ))):=by
  dsimp only
  obtain ⟨k,d,l,d0,lm,H⟩:=top_layer_mixture U y
  let P:=subsetAvg U t (top y)
  have Pe:P=∑ i,d i*(1-noHitLow (l i) U.card t):=H t tm
  have E:=hypergeom_layer_jensen (univ:Finset (Fin k)) d l U.card t j n tm jm nt np
      (fun i _=>d0 i) (fun i _=>lm i) P Pp Pe
  dsimp only at E
  have Y:average (fun i=>(y i:ℝ)) U=∑ i,d i*((U.card:ℝ)-(l i:ℝ))/(U.card:ℝ):=by
    rw [←top_rank_one_mean U y,H 1 (by omega)]
    apply sum_congr rfl
    intro i hi
    have mp:0<(U.card:ℝ):=by exact_mod_cast (show 0<U.card by omega)
    unfold noHitLow
    rw [Nat.choose_one_right,Nat.choose_one_right]
    field_simp [mp.ne'] <;> ring
  rw [H j jm.le,Y]
  exact E

#print axioms peel_levels_lt
#print axioms peel_pointwise
#print axioms top_layer_mixture
#print axioms arbitrary_top_rank_ratio
end
end HeterogeneousSure
end OrderValue
