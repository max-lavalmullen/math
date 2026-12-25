import MathProofs.OrderValueSureSymmetry.ExactSubsetGap
import MathProofs.OrderValueSureSymmetry.GroupedRecurrences
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α] {F:ℝ→ℝ}{c:α→NNReal}{B:ℝ}{U:Finset α}

/-- Closed form for the announced suffix excess with exactly two sure
levels, where the smaller level is at the activity threshold. -/
theorem subsetV_group_closed (M:Recurrences F c B U)(p:α→Prop)[DecidablePred p]
    (a d:NNReal)(ad:d≤a)(hc:∀ k∈U,c k=if p k then a else d)
    (muB:F 0≤B)(hF:StageShape F)(hd:F d=B)
    (S:Finset α)(hs:S⊆U):
    subsetV M S=((S.card:ℝ)+1)*(F a-B)*(groupCount p S:ℝ)/((groupCount p S:ℝ)+1):=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h0:S=∅
    · subst S; simp [subsetV_empty M muB,groupCount]
    have ne:S.Nonempty:=nonempty_iff_ne_empty.mpr h0
    let i:=groupCount p S
    let j:=groupCount (fun k=>¬p k) S
    have card:i+j=S.card:=groupCount_add p S
    have cp:0<(S.card:ℝ):=by exact_mod_cast card_pos.mpr ne
    have topE:=top_group p c S a d ad (fun k hk=>hc k (hs hk))
    have topAct:B≤F (top c S):=by
      obtain ⟨k,hk⟩:=ne
      have l:(d:ℝ)≤(c k:ℝ):=by
        rw [hc k (hs hk)];split
        · exact_mod_cast ad
        · rfl
      rw [←hd]
      exact hF.mono (l.trans (le_top c hk))
    have eqR:=subsetV_rec M S hs ne topAct
    have eqSum:(∑ k∈S,subsetV M (S.erase k))=
        (i:ℝ)*((S.card:ℝ)*(F a-B)*((i-1:ℕ):ℝ)/(((i-1:ℕ):ℝ)+1))+
        (j:ℝ)*((S.card:ℝ)*(F a-B)*(i:ℝ)/((i:ℝ)+1)):=by
      apply group_sum p S
      · intro k hk yes
        rw [ih _ (erase_ssubset hk) ((erase_subset k S).trans hs),
          card_erase_of_mem hk,Nat.cast_sub (card_pos.mpr ne),Nat.cast_one,sub_add_cancel,
          groupCount_erase_yes p S k hk yes]
      · intro k hk no
        rw [ih _ (erase_ssubset hk) ((erase_subset k S).trans hs),
          card_erase_of_mem hk,Nat.cast_sub (card_pos.mpr ne),Nat.cast_one,sub_add_cancel,
          groupCount_erase_no p S k no]
    rw [eqSum,topE] at eqR
    change (S.card:ℝ)*subsetV M S=(S.card:ℝ)*(F (groupTop (a:ℝ) (d:ℝ) i j)-B)+_ at eqR
    change subsetV M S=((S.card:ℝ)+1)*(F a-B)*(i:ℝ)/((i:ℝ)+1)
    have jc: (i:ℝ)+(j:ℝ)=S.card:=by exact_mod_cast card
    by_cases iz:i=0
    · have jp:0<j:=by have hp:=card_pos.mpr ne;omega
      rw [iz] at eqR ⊢
      simp [groupTop,jp,hd] at eqR ⊢
      exact eqR.resolve_left h0
    · have ip : 0 < i :=Nat.pos_of_ne_zero iz
      have ipr:0<(i:ℝ):=by exact_mod_cast ip
      simp only [groupTop,if_pos ip,Nat.cast_sub (show 1 ≤ i from by omega),Nat.cast_one,sub_add_cancel] at eqR
      have goal: (S.card:ℝ)*(((S.card:ℝ)+1)*(F a-B)*(i:ℝ)/((i:ℝ)+1)) =
          (S.card:ℝ)*(F a-B)+(i:ℝ)*((S.card:ℝ)*(F a-B)*((i:ℝ)-1)/(i:ℝ))+
          (j:ℝ)*((S.card:ℝ)*(F a-B)*(i:ℝ)/((i:ℝ)+1)):=by
        rw [←jc]
        field_simp [ipr.ne',show (i:ℝ)+1≠0 by positivity] <;> ring
      apply mul_left_cancel₀ cp.ne'
      linarith only [eqR,goal]

#print axioms subsetV_group_closed
end
end HeterogeneousSure
end OrderValue
