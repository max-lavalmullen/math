import MathProofs.OrderValueSureSymmetry.GroupedRecurrences
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
variable {α ι:Type*} [DecidableEq α] [DecidableEq ι] [Fintype ι]

def groupCounts (g:α→ι)(S:Finset α)(j:ι):ℕ:=(S.filter (fun i=>g i=j)).card

theorem groupCounts_sum (g:α→ι)(S:Finset α):
    ∑ j,groupCounts g S j=S.card:=by
  have E:=sum_fiberwise S g (fun _=> (1:ℕ))
  simpa [groupCounts] using E

theorem groupCounts_erase (g:α→ι)(S:Finset α)(i:α)(hi:i∈S):
    groupCounts g (S.erase i)=Function.update (groupCounts g S) (g i) (groupCounts g S (g i)-1):=by
  funext j
  by_cases e:j=g i
  · subst j
    simp only [Function.update_self,groupCounts,filter_erase]
    have H:i∈S.filter (fun u=>g u=g i):=mem_filter.mpr ⟨hi,rfl⟩
    exact card_erase_of_mem H
  · simp only [Function.update_of_ne e,groupCounts,filter_erase]
    rw [erase_eq_of_notMem]
    simp [Ne.symm e]

theorem groupCounts_mono (g:α→ι){S U:Finset α}(h:S⊆U)(j:ι):
    groupCounts g S j≤groupCounts g U j:=card_le_card (filter_subset_filter _ h)

theorem multi_group_sum (g:α→ι)(S:Finset α)(f:α→ℝ)(a:ι→ℝ)
    (h:∀ i∈S,f i=a (g i)):
    (∑ i∈S,f i)=∑ j,(groupCounts g S j:ℝ)*a j:=by
  rw [←sum_fiberwise S g f]
  apply sum_congr rfl
  intro j hj
  rw [show (∑ i∈S.filter (fun i=>g i=j),f i)=∑ i∈S.filter (fun i=>g i=j),a j by
    exact sum_congr rfl (fun i hi=>by rw [h i (mem_filter.mp hi).1,(mem_filter.mp hi).2])]
  simp [groupCounts,nsmul_eq_mul]

def groupMultiTop (a:ι→NNReal)(k:ι→ℕ):ℝ:=top a (univ.filter (fun j=>0<k j))

theorem top_multi_group (g:α→ι)(c:α→NNReal)(S:Finset α)(a:ι→NNReal)
    (hc:∀ i∈S,c i=a (g i)):
    top c S=groupMultiTop a (groupCounts g S):=by
  unfold groupMultiTop
  apply le_antisymm
  · apply top_le c (top_nonneg a _)
    intro i hi
    rw [hc i hi]
    apply le_top a
    exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩⟩
  · apply top_le a (top_nonneg c _)
    intro j hj
    have H:=mem_filter.mp hj
    obtain ⟨i,hi⟩:=card_pos.mp H.2
    have E:=mem_filter.mp hi
    rw [←E.2,←hc i E.1]
    exact le_top c E.1

structure MultiGroupTable (F:ℝ→ℝ)(a:ι→NNReal)(B:ℝ)(K:ι→ℕ) where
  H : (ι→ℕ)→ℝ
  R : (ι→ℕ)→ℝ
  HB : (ι→ℕ)→ℝ
  RB : (ι→ℕ)→ℝ
  h_rec : ∀ k,(∀ j,k j≤K j)→(((∑ j,k j:ℕ):ℝ)+1)*H k=
      F (groupMultiTop a k)+∑ j,(k j:ℝ)*max (a j:ℝ) (H (Function.update k j (k j-1)))
  r_rec : ∀ k,(∀ j,k j≤K j)→(((∑ j,k j:ℕ):ℝ)+1)*R k=
      max B (F (groupMultiTop a k))+∑ j,(k j:ℝ)*R (Function.update k j (k j-1))
  hb_rec : ∀ k,(∀ j,k j≤K j)→(((∑ j,k j:ℕ):ℝ)+2)*HB k=
      F B+max B (H k)+∑ j,(k j:ℝ)*max (a j:ℝ) (HB (Function.update k j (k j-1)))
  rb_rec : ∀ k,(∀ j,k j≤K j)→(((∑ j,k j:ℕ):ℝ)+2)*RB k=
      F B+R k+∑ j,(k j:ℝ)*RB (Function.update k j (k j-1))

theorem multi_group_table_exact {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
    (M:Recurrences F c B U)(g:α→ι)(a:ι→NNReal)(hc:∀ i∈U,c i=a (g i))
    (T:MultiGroupTable F a B (groupCounts g U))(S:Finset α)(hs:S⊆U):
    let k:=groupCounts g S
    M.H S=T.H k ∧ M.R S=T.R k ∧ M.HB S=T.HB k ∧ M.RB S=T.RB k:=by
  dsimp only
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let k:=groupCounts g S
    have card:S.card=∑ j,k j:=(groupCounts_sum g S).symm
    have kb:∀ j,k j≤groupCounts g U j:=groupCounts_mono g hs
    have topEq:top c S=groupMultiTop a k:=top_multi_group g c S a (fun i hi=>hc i (hs hi))
    have ih1(i:α)(hi:i∈S):
        M.H (S.erase i)=T.H (Function.update k (g i) (k (g i)-1)) ∧
        M.R (S.erase i)=T.R (Function.update k (g i) (k (g i)-1)) ∧
        M.HB (S.erase i)=T.HB (Function.update k (g i) (k (g i)-1)) ∧
        M.RB (S.erase i)=T.RB (Function.update k (g i) (k (g i)-1)):=by
      have I:=ih _ (erase_ssubset hi) ((erase_subset i S).trans hs)
      rw [groupCounts_erase g S i hi] at I
      exact I
    have Hsum:(∑ i∈S,max (c i:ℝ) (M.H (S.erase i)))=
      ∑ j,(k j:ℝ)*max (a j:ℝ) (T.H (Function.update k j (k j-1))):=by
      apply multi_group_sum g
      intro i hi
      rw [hc i (hs hi),(ih1 i hi).1]
    have Rsum:(∑ i∈S,M.R (S.erase i))=∑ j,(k j:ℝ)*T.R (Function.update k j (k j-1)):=by
      apply multi_group_sum g
      intro i hi;exact (ih1 i hi).2.1
    have HBsum:(∑ i∈S,max (c i:ℝ) (M.HB (S.erase i)))=
      ∑ j,(k j:ℝ)*max (a j:ℝ) (T.HB (Function.update k j (k j-1))):=by
      apply multi_group_sum g
      intro i hi
      rw [hc i (hs hi),(ih1 i hi).2.2.1]
    have RBsum:(∑ i∈S,M.RB (S.erase i))=∑ j,(k j:ℝ)*T.RB (Function.update k j (k j-1)):=by
      apply multi_group_sum g
      intro i hi;exact (ih1 i hi).2.2.2
    have p1:0<((∑ j,k j:ℕ):ℝ)+1:=by positivity
    have p2:0<((∑ j,k j:ℕ):ℝ)+2:=by positivity
    have H:M.H S=T.H k:=by
      have E:=M.h_rec S hs
      rw [card,topEq,Hsum] at E
      have J:=T.h_rec k kb
      apply mul_left_cancel₀ p1.ne'
      rw [E,J]
    have R:M.R S=T.R k:=by
      have E:=M.r_rec S hs
      rw [card,topEq,Rsum] at E
      have J:=T.r_rec k kb
      apply mul_left_cancel₀ p1.ne'
      rw [E,J]
    have HB:M.HB S=T.HB k:=by
      have E:=M.hb_rec S hs
      rw [card,H,HBsum] at E
      have J:=T.hb_rec k kb
      apply mul_left_cancel₀ p2.ne'
      rw [E,J]
    have RB:M.RB S=T.RB k:=by
      have E:=M.rb_rec S hs
      rw [card,R,RBsum] at E
      have J:=T.rb_rec k kb
      apply mul_left_cancel₀ p2.ne'
      rw [E,J]
    exact ⟨H,R,HB,RB⟩
def orderedGroupTopQ {n:ℕ}(a:Fin n→ℚ)(k:Fin n→ℕ):ℚ:=
  if h:(univ.filter (fun j=>0<k j)).Nonempty then a ((univ.filter (fun j=>0<k j)).min' h) else 0

theorem orderedGroupTop_eq {n:ℕ}(a:Fin n→ℚ)(b:Fin n→NNReal)(k:Fin n→ℕ)
    (sort:Antitone b)(cast:∀ j,(b j:ℝ)=(a j:ℝ)):
    groupMultiTop b k=(orderedGroupTopQ a k:ℝ):=by
  unfold groupMultiTop orderedGroupTopQ
  split_ifs with h
  · rw [←cast]
    apply le_antisymm _ (le_top b (min'_mem _ h))
    apply top_le b (NNReal.coe_nonneg _)
    intro i hi
    exact_mod_cast sort (min'_le _ _ hi)
  · have H:(univ.filter (fun j=>0<k j))=∅:=not_nonempty_iff_eq_empty.mp h
    rw [H,top_empty,Rat.cast_zero]

#print axioms orderedGroupTop_eq
#print axioms multi_group_table_exact
end
end StrongAverage
end HeterogeneousSure
end OrderValue
