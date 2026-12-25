import MathProofs.OrderValueHeterogeneousSure.Main
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

def groupCount (p:α→Prop)[DecidablePred p](S:Finset α):ℕ:=(S.filter p).card

theorem groupCount_add (p:α→Prop)[DecidablePred p](S:Finset α):
    groupCount p S+groupCount (fun i=>¬p i) S=S.card:=by
  exact filter_card_add_filter_neg_card_eq_card p

theorem groupCount_erase_yes (p:α→Prop)[DecidablePred p](S:Finset α)(i:α)(hi:i∈S)(hp:p i):
    groupCount p (S.erase i)=groupCount p S-1:=by
  unfold groupCount
  rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hi,hp⟩)]

theorem groupCount_erase_no (p:α→Prop)[DecidablePred p](S:Finset α)(i:α)(hp:¬p i):
    groupCount p (S.erase i)=groupCount p S:=by
  unfold groupCount
  rw [filter_erase,erase_eq_of_notMem]
  simpa [mem_filter,hp]

theorem groupCount_mono (p:α→Prop)[DecidablePred p]{S U:Finset α}(h:S⊆U):
    groupCount p S≤groupCount p U:=card_le_card (filter_subset_filter p h)

theorem group_sum (p:α→Prop)[DecidablePred p](S:Finset α)(f:α→ℝ)(A D:ℝ)
    (ha:∀ i∈S,p i→f i=A)(hd:∀ i∈S,¬p i→f i=D):
    (∑ i∈S,f i)=(groupCount p S:ℝ)*A+(groupCount (fun i=>¬p i) S:ℝ)*D:=by
  rw [←sum_filter_add_sum_filter_not S p f]
  have EA:(∑ i∈S.filter p,f i)=∑ i∈S.filter p,A:=sum_congr rfl fun i hi=>ha i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have ED:(∑ i∈S.filter (fun i=>¬p i),f i)=∑ i∈S.filter (fun i=>¬p i),D:=sum_congr rfl fun i hi=>hd i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  rw [EA,ED]
  simp [groupCount]

def groupTop (a d:ℝ)(i j:ℕ):ℝ:=if i>0 then a else if j>0 then d else 0

theorem top_group (p:α→Prop)[DecidablePred p](c:α→NNReal)(S:Finset α)
    (a d:NNReal)(ad:d≤a)(hc:∀ k∈S,c k=if p k then a else d):
    top c S=groupTop a d (groupCount p S) (groupCount (fun i=>¬p i) S):=by
  unfold groupTop
  by_cases h:0<groupCount p S
  · rw [if_pos h]
    obtain ⟨k,hk⟩:=card_pos.mp (show 0<(S.filter p).card from h)
    have K:=mem_filter.mp hk
    have V:c k=a:=by rw [hc k K.1,if_pos K.2]
    apply le_antisymm
    · apply top_le c (NNReal.coe_nonneg a)
      intro i hi
      rw [hc i hi]
      split
      · rfl
      · exact_mod_cast ad
    · rw [←V];exact le_top c K.1
  · rw [if_neg h]
    by_cases h':0<groupCount (fun i=>¬p i) S
    · rw [if_pos h']
      obtain ⟨k,hk⟩:=card_pos.mp (show 0<(S.filter (fun i=>¬p i)).card from h')
      have K:=mem_filter.mp hk
      have V:c k=d:=by rw [hc k K.1,if_neg K.2]
      apply le_antisymm
      · apply top_le c (NNReal.coe_nonneg d)
        intro i hi
        have np:¬p i:=by intro hp;exact h (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩)
        rw [hc i hi,if_neg np]
      · rw [←V];exact le_top c K.1
    · rw [if_neg h']
      have E:=groupCount_add p S
      have h0:S=∅:=card_eq_zero.mp (by omega)
      rw [h0,top_empty]

/-- A table of four backward-induction quantities indexed by counts of
two distinct sure values, with checked equations on its finite domain. -/
structure GroupTable (F:ℝ→ℝ)(a d B:ℝ)(A D:ℕ) where
  H : ℕ→ℕ→ℝ
  R : ℕ→ℕ→ℝ
  HB : ℕ→ℕ→ℝ
  RB : ℕ→ℕ→ℝ
  h_rec : ∀ i≤A,∀ j≤D,((i:ℝ)+j+1)*H i j=
      F (groupTop a d i j)+(i:ℝ)*max a (H (i-1) j)+(j:ℝ)*max d (H i (j-1))
  r_rec : ∀ i≤A,∀ j≤D,((i:ℝ)+j+1)*R i j=
      max B (F (groupTop a d i j))+(i:ℝ)*R (i-1) j+(j:ℝ)*R i (j-1)
  hb_rec : ∀ i≤A,∀ j≤D,((i:ℝ)+j+2)*HB i j=
      F B+max B (H i j)+(i:ℝ)*max a (HB (i-1) j)+(j:ℝ)*max d (HB i (j-1))
  rb_rec : ∀ i≤A,∀ j≤D,((i:ℝ)+j+2)*RB i j=
      F B+R i j+(i:ℝ)*RB (i-1) j+(j:ℝ)*RB i (j-1)

theorem group_table_exact {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}
    (M:Recurrences F c B U)(p:α→Prop)[DecidablePred p](a d:NNReal)(ad:d≤a)
    (hc:∀ k∈U,c k=if p k then a else d)
    (T:GroupTable F a d B (groupCount p U) (groupCount (fun i=>¬p i) U))
    (S:Finset α)(hs:S⊆U):
    let i:=groupCount p S
    let j:=groupCount (fun k=>¬p k) S
    M.H S=T.H i j ∧ M.R S=T.R i j ∧ M.HB S=T.HB i j ∧ M.RB S=T.RB i j:=by
  dsimp only
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let i:=groupCount p S
    let j:=groupCount (fun k=>¬p k) S
    have card:S.card=i+j:=(groupCount_add p S).symm
    have ia:i≤groupCount p U:=groupCount_mono p hs
    have jb:j≤groupCount (fun k=>¬p k) U:=groupCount_mono _ hs
    have topEq:top c S=groupTop a d i j:=top_group p c S a d ad (fun k hk=>hc k (hs hk))
    have ihA(k:α)(hk:k∈S)(hp:p k):
        M.H (S.erase k)=T.H (i-1) j ∧ M.R (S.erase k)=T.R (i-1) j ∧
        M.HB (S.erase k)=T.HB (i-1) j ∧ M.RB (S.erase k)=T.RB (i-1) j:=by
      have I:=ih _ (erase_ssubset hk) ((erase_subset k S).trans hs)
      rw [groupCount_erase_yes p S k hk hp,groupCount_erase_no (fun k=>¬p k) S k (by simpa using hp)] at I
      exact I
    have ihD(k:α)(hk:k∈S)(hp:¬p k):
        M.H (S.erase k)=T.H i (j-1) ∧ M.R (S.erase k)=T.R i (j-1) ∧
        M.HB (S.erase k)=T.HB i (j-1) ∧ M.RB (S.erase k)=T.RB i (j-1):=by
      have I:=ih _ (erase_ssubset hk) ((erase_subset k S).trans hs)
      rw [groupCount_erase_no p S k hp,groupCount_erase_yes (fun k=>¬p k) S k hk hp] at I
      exact I
    have Hsum:(∑ k∈S,max (c k:ℝ) (M.H (S.erase k)))=(i:ℝ)*max (a:ℝ) (T.H (i-1) j)+(j:ℝ)*max (d:ℝ) (T.H i (j-1)):=by
      apply group_sum p
      · intro k hk hp;rw [hc k (hs hk),if_pos hp,(ihA k hk hp).1]
      · intro k hk hp;rw [hc k (hs hk),if_neg hp,(ihD k hk hp).1]
    have Rsum:(∑ k∈S,M.R (S.erase k))=(i:ℝ)*T.R (i-1) j+(j:ℝ)*T.R i (j-1):=by
      apply group_sum p
      · intro k hk hp;exact (ihA k hk hp).2.1
      · intro k hk hp;exact (ihD k hk hp).2.1
    have HBsum:(∑ k∈S,max (c k:ℝ) (M.HB (S.erase k)))=(i:ℝ)*max (a:ℝ) (T.HB (i-1) j)+(j:ℝ)*max (d:ℝ) (T.HB i (j-1)):=by
      apply group_sum p
      · intro k hk hp;rw [hc k (hs hk),if_pos hp,(ihA k hk hp).2.2.1]
      · intro k hk hp;rw [hc k (hs hk),if_neg hp,(ihD k hk hp).2.2.1]
    have RBsum:(∑ k∈S,M.RB (S.erase k))=(i:ℝ)*T.RB (i-1) j+(j:ℝ)*T.RB i (j-1):=by
      apply group_sum p
      · intro k hk hp;exact (ihA k hk hp).2.2.2
      · intro k hk hp;exact (ihD k hk hp).2.2.2
    have p1:0<(i:ℝ)+j+1:=by positivity
    have p2:0<(i:ℝ)+j+2:=by positivity
    have H:M.H S=T.H i j:=by
      have E:=M.h_rec S hs
      rw [card,Nat.cast_add,topEq,Hsum] at E
      have J:=T.h_rec i ia j jb
      apply mul_left_cancel₀ p1.ne'
      rw [E, J] <;> ring
    have R:M.R S=T.R i j:=by
      have E:=M.r_rec S hs
      rw [card,Nat.cast_add,topEq,Rsum] at E
      have J:=T.r_rec i ia j jb
      apply mul_left_cancel₀ p1.ne'
      rw [E, J] <;> ring
    have HB:M.HB S=T.HB i j:=by
      have E:=M.hb_rec S hs
      rw [card,Nat.cast_add,H,HBsum] at E
      have J:=T.hb_rec i ia j jb
      apply mul_left_cancel₀ p2.ne'
      rw [E, J] <;> ring
    have RB:M.RB S=T.RB i j:=by
      have E:=M.rb_rec S hs
      rw [card,Nat.cast_add,R,RBsum] at E
      have J:=T.rb_rec i ia j jb
      apply mul_left_cancel₀ p2.ne'
      rw [E, J] <;> ring
    exact ⟨H,R,HB,RB⟩

#print axioms group_table_exact
end
end HeterogeneousSure
end OrderValue
