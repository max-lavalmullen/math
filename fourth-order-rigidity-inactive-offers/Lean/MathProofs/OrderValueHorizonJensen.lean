import MathProofs.OrderValueHorizonApproximationRate
namespace OrderValue
open MeasureTheory Filter Topology Set Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- All full permutations of a nonempty finite set, grouped by the first label. -/
def headLists {n:ℕ}(S:Finset (Fin n)) : List (List (Fin n)) :=
  S.toList.flatMap (fun i=>((S.erase i).toList.permutations).map (List.cons i))

theorem headLists_nodup {n:ℕ}(S:Finset (Fin n)): (headLists S).Nodup:=by
  unfold headLists
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i hi
    exact (List.nodup_permutations _ (Finset.nodup_toList _)).map (fun _ _ h=>List.cons.inj h|>.2)
  · apply (Finset.nodup_toList S).imp
    intro i j hij
    intro L hi hj
    obtain ⟨a,ha,EA⟩:=List.mem_map.mp hi
    obtain ⟨b,hb,EB⟩:=List.mem_map.mp hj
    exact hij (List.cons.inj (EA.trans EB.symm)).1

theorem headLists_perm {n:ℕ}(S:Finset (Fin n))(hne:S.Nonempty):
    List.Perm (headLists S) S.toList.permutations:=by
  apply (List.perm_ext_iff_of_nodup (headLists_nodup S) (List.nodup_permutations _ (Finset.nodup_toList _))).mpr
  intro L
  constructor
  · intro h
    obtain ⟨i,hi,hl⟩:=List.mem_flatMap.mp h
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hl
    have P:=List.mem_permutations.mp ha
    apply List.mem_permutations.mpr
    have ND:(i::a).Nodup:=by
      apply List.nodup_cons.mpr
      refine ⟨?_,P.nodup_iff.mpr (Finset.nodup_toList _)⟩
      intro A
      have K:=P.mem_iff.mp A
      simpa using K
    apply (List.perm_ext_iff_of_nodup ND (Finset.nodup_toList S)).mpr
    · intro j
      simp only [List.mem_cons,Finset.mem_toList]
      have T:j∈a ↔ j∈S.erase i:=by simpa only [Finset.mem_toList] using P.mem_iff (a:=j)
      rw [T,Finset.mem_erase]
      have I:i∈S:=Finset.mem_toList.mp hi
      constructor
      · rintro (rfl|⟨_,H⟩)
        · exact I
        · exact H
      · intro H
        by_cases E:j=i <;> simp [E,H]
  · intro h
    have P:=List.mem_permutations.mp h
    cases L with
    | nil=>
      obtain ⟨i,hi⟩:=hne
      have T:=P.mem_iff.mpr (Finset.mem_toList.mpr hi)
      simp at T
    | cons i L=>
      have I:i∈S:=Finset.mem_toList.mp (P.mem_iff.mp (by simp))
      have K:(i::L).Nodup:=P.nodup_iff.mpr (Finset.nodup_toList S)
      have A:List.Perm L (S.erase i).toList:=by
        apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mp K).2 (Finset.nodup_toList _)).mpr
        intro j
        simp only [Finset.mem_toList,Finset.mem_erase]
        constructor
        · intro J
          refine ⟨?_,Finset.mem_toList.mp (P.mem_iff.mp (by simp [J]))⟩
          intro E; subst j; exact (List.nodup_cons.mp K).1 J
        · rintro ⟨N,J⟩
          have O:=P.mem_iff.mpr (Finset.mem_toList.mpr J)
          simpa [N] using O
      unfold headLists
      apply List.mem_flatMap.mpr
      exact ⟨i,Finset.mem_toList.mpr I,List.mem_map.mpr ⟨L,List.mem_permutations.mpr A,rfl⟩⟩

theorem list_sum_map_le {α:Type*}(l:List α)(f g:α→ℝ)(h:∀ x∈l,f x≤g x):
    (l.map f).sum≤(l.map g).sum:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])))

theorem list_sum_map_finset_sum {α β:Type*}(l:List α)(s:Finset β)(f:α→β→ℝ):
    (l.map (fun x=>∑ j∈s,f x j)).sum=∑ j∈s,(l.map (fun x=>f x j)).sum:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem list_sum_map_affine {α:Type*}(l:List α)(f:α→ℝ)(a b:ℝ):
    (l.map (fun x=>a*f x+b)).sum=a*(l.map f).sum+l.length*b:=by
  induction l with
  | nil=>simp
  | cons x l ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,ih];ring

theorem freeStage_jensen_list {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n)(L:List ℝ)(hn:L≠[]):
    momStage D i (L.sum/L.length)≤(L.map (momStage D i)).sum/L.length:=by
  have P:(0:ℝ)<L.length:=by exact_mod_cast (List.length_pos.mpr hn)
  have Q (j:Fin k):max (D.2.1 i j) (D.1 i j*(L.sum/L.length))≤
      (L.map (fun t=>max (D.2.1 i j) (D.1 i j*t))).sum/L.length:=by
    apply (le_div_iff₀ P).2
    rw [max_mul_of_nonneg _ _ P.le]
    apply max_le
    · have E:=list_sum_map_le L (fun _=>D.2.1 i j) (fun t=>max (D.2.1 i j) (D.1 i j*t)) (fun _ _=>le_max_left _ _)
      have C:(L.map (fun _=>D.2.1 i j)).sum=D.2.1 i j*L.length:=by
        simpa [mul_comm] using list_sum_map_affine L id 0 (D.2.1 i j)
      rwa [C] at E
    · have E:=list_sum_map_le L (fun t=>D.1 i j*t) (fun t=>max (D.2.1 i j) (D.1 i j*t)) (fun _ _=>le_max_right _ _)
      have C:(L.map (fun t=>D.1 i j*t)).sum=D.1 i j*L.sum:=by
        simpa using list_sum_map_affine L id (D.1 i j) 0
      have K:D.1 i j*(L.sum/L.length)*L.length=D.1 i j*L.sum:=by field_simp
      rwa [K,←C]
  unfold momStage
  calc
    _ ≤ ∑ j,(L.map (fun t=>max (D.2.1 i j) (D.1 i j*t))).sum/L.length:=sum_le_sum (fun j _=>Q j)
    _ = _ :=by rw [←sum_div,list_sum_map_finset_sum]

def revealedSetAvg {n:ℕ}(F:Fin n→ℝ→ℝ)(S:Finset (Fin n)):ℝ:=
  ((S.toList.permutations.map (revealedStage F)).sum)/(S.card.factorial:ℝ)

theorem revealedSetAvg_empty {n:ℕ}(F:Fin n→ℝ→ℝ):revealedSetAvg F ∅=0:=by
  simp [revealedSetAvg,revealedStage,List.permutations]

theorem list_sum_flatMap' {α:Type*}(L:List α)(f:α→List ℝ):
    (L.flatMap f).sum=(L.map (fun x=>(f x).sum)).sum:=by
  induction L with
  | nil=>simp
  | cons a L ih=>simp [ih]

theorem freeStage_mono_for_jensen {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(i:Fin n){t u:ℝ}(ht:t≤u):
    momStage D i t≤momStage D i u:=by
  exact sum_le_sum (fun j _=>max_le_max_left _ (mul_le_mul_of_nonneg_left ht (free_coords h i j).1.1))

theorem revealedSetAvg_head {n:ℕ}(F:Fin n→ℝ→ℝ)(S:Finset (Fin n))(hne:S.Nonempty):
    (S.toList.permutations.map (revealedStage F)).sum=
      ∑ i∈S,(((S.erase i).toList.permutations).map (fun L=>F i (revealedStage F L))).sum:=by
  rw [←((headLists_perm S hne).map (revealedStage F)).sum_eq]
  unfold headLists
  rw [List.map_flatMap, list_sum_flatMap']
  simp only [List.map_map,Function.comp_def,revealedStage,Finset.sum_map_toList]

theorem revealedSetAvg_head_avg {n:ℕ}(F:Fin n→ℝ→ℝ)(S:Finset (Fin n))(hne:S.Nonempty):
    revealedSetAvg F S =
      (∑ i∈S,(((S.erase i).toList.permutations).map (fun L=>F i (revealedStage F L))).sum/
        ((S.erase i).card.factorial:ℝ))/(S.card:ℝ):=by
  unfold revealedSetAvg
  rw [revealedSetAvg_head F S hne]
  have C:0<S.card:=card_pos.mpr hne
  have E:S.card=(S.card-1)+1:=by omega
  have D:(S.card.factorial:ℝ)=(S.card:ℝ)*((S.card-1).factorial:ℝ):=by
    exact_mod_cast (show S.card.factorial=S.card*(S.card-1).factorial by
      conv_lhs=>rw [E,Nat.factorial_succ]
      rw [←E])
  rw [D]
  have K:(∑ i∈S, (List.map (fun L=>F i (revealedStage F L)) (S.erase i).toList.permutations).sum /
         ((S.erase i).card.factorial:ℝ))=
        (∑ i∈S,(List.map (fun L=>F i (revealedStage F L)) (S.erase i).toList.permutations).sum) /
          ((S.card-1).factorial:ℝ):=by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i hi
    rw [card_erase_of_mem hi]
  rw [K]
  ring

/-- Revealing the entire permutation cannot reduce either compactified
or ordinary finite-law stopping value. The proof uses the exact permutation
grouping and the convexity of every mean-coordinate stage. -/
theorem hidden_le_revealedSetAvg {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m)(l:ℕ)(S:Finset (Fin n))(hl:S.card=l):
    hiddenStage (momStage D) l S≤revealedSetAvg (momStage D) S:=by
  induction l generalizing S with
  | zero=>
    have E:S=∅:=card_eq_zero.mp hl
    simp [E,hiddenStage,revealedSetAvg_empty]
  | succ l ih=>
    have C:S.Nonempty:=card_pos.mp (by omega)
    rw [revealedSetAvg_head_avg _ _ C]
    unfold hiddenStage
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i hi
    have H:(S.erase i).card=l:=by rw [card_erase_of_mem hi,hl];omega
    let L:=((S.erase i).toList.permutations)
    let V:=L.map (revealedStage (momStage D))
    have Llen:L.length=(S.erase i).card.factorial:=by simp [L,List.length_permutations]
    have Vlen:V.length=(S.erase i).card.factorial:=by simpa [V] using Llen
    have Vne:V≠[]:=by intro E; rw [E,List.length_nil] at Vlen; exact (Nat.factorial_ne_zero _ Vlen.symm)
    have T:revealedSetAvg (momStage D) (S.erase i)=V.sum/V.length:=by simp [revealedSetAvg,V,L,Vlen]
    have A:=(freeStage_mono_for_jensen h i (ih _ H))
    rw [T] at A
    have J:=freeStage_jensen_list h i V Vne
    refine A.trans (J.trans ?_)
    simp only [V,L,List.map_map,Function.comp_def,Vlen,le_refl]

theorem compactified_hidden_le_revealed {n k:ℕ}{m:Fin n→ℝ}{D:HorizonMomentData n k}
    (h:D∈freeAdmissible m):momHidden D≤momRevealed D:=by
  unfold momHidden momRevealed hiddenOrder revealedOrder
  simpa [revealedSetAvg] using hidden_le_revealedSetAvg h n Finset.univ (by simp)

theorem closure_hidden_le_revealed {n:ℕ}{m:Fin n→ℝ}{y:ℝ×ℝ}
    (hy:y∈closure (horizonPairs m)):y.1≤y.2:=by
  rw [horizonPairs_closure_eq] at hy
  obtain ⟨D,hD,rfl⟩:=hy
  exact compactified_hidden_le_revealed hD

theorem finite_hidden_le_revealed {n k:ℕ}(W:Fin n→Law k):
    hiddenOrder (fun i=>stop (W i))≤revealedOrder (fun i=>stop (W i)):=by
  have H:=compactified_hidden_le_revealed (freeData_admissible (fun i=>mu (W i)) W (fun _=>rfl))
  unfold momHidden momRevealed at H
  rwa [freeData_stage] at H

#print axioms closure_hidden_le_revealed
#print axioms finite_hidden_le_revealed
#print axioms revealedSetAvg_head_avg
#print axioms hidden_le_revealedSetAvg
#print axioms compactified_hidden_le_revealed

#print axioms headLists_perm
#print axioms freeStage_jensen_list
#print axioms revealedSetAvg_head
end
end OrderValue
