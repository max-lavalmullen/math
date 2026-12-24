import MathProofs.OrderValueSureSymmetry.GroupedRecurrences
import MathProofs.OrderValueActiveCounts.DeletionIncidence
import MathProofs.OrderValueActiveCounts.SubsetAverages
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

def groupHit (p:α→Prop)[DecidablePred p](S:Finset α):ℝ:=if 0<groupCount p S then 1 else 0

/-- Count a marked high label in an enlarged subset, weighting each
possible mark by the reciprocal number of high labels. -/
theorem inverse_count_incidence (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ):
    (∑ T∈U.powersetCard r,(((groupCount p U:ℝ)+1)/((groupCount p T:ℝ)+1)-1))=
    ∑ S∈U.powersetCard (r+1),groupHit p S:=by
  let f:Finset α→α→ℝ:=fun T i=>if p i then 1/((groupCount p T:ℝ)+1) else 0
  have E:=sum_delete_incidence_weighted U r f
  have left:(∑ S∈U.powersetCard (r+1),∑ i∈S,f (S.erase i) i)=∑ S∈U.powersetCard (r+1),groupHit p S:=by
    apply sum_congr rfl
    intro S hS
    have eqG:(∑ i∈S,f (S.erase i) i)=(groupCount p S:ℝ)*(1/(groupCount p S:ℝ))+(groupCount (fun i=>¬p i) S:ℝ)*0:=by
      apply group_sum p S
      · intro i hi hp
        simp only [f,if_pos hp,groupCount_erase_yes p S i hi hp]
        have pos : 1 ≤ groupCount p S := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩
        rw [Nat.cast_sub pos,Nat.cast_one,sub_add_cancel]
      · intro i hi hp
        simp [f,hp]
    rw [eqG]
    by_cases h:0<groupCount p S
    · have hR:0<(groupCount p S:ℝ):=by exact_mod_cast h
      rw [groupHit,if_pos h]
      field_simp
    · have h0:groupCount p S=0:=by omega
      simp [groupHit,h0]
  have right:(∑ T∈U.powersetCard r,∑ i∈U\T,f T i)=
      ∑ T∈U.powersetCard r,(((groupCount p U:ℝ)+1)/((groupCount p T:ℝ)+1)-1):=by
    apply sum_congr rfl
    intro T ht
    have hs: T⊆U:=(mem_powersetCard.mp ht).1
    have count:groupCount p (U\T)=groupCount p U-groupCount p T:=by
      unfold groupCount
      have fs:(U\T).filter p=(U.filter p)\(T.filter p):=by ext i; simp;tauto
      rw [fs,card_sdiff (filter_subset_filter p hs)]
    have eqG:(∑ i∈U\T,f T i)=(groupCount p (U\T):ℝ)*(1/((groupCount p T:ℝ)+1))+(groupCount (fun i=>¬p i) (U\T):ℝ)*0:=by
      apply group_sum p _
      · intro i hi hp; simp [f,hp]
      · intro i hi hp; simp [f,hp]
    rw [eqG,count,Nat.cast_sub (groupCount_mono p hs)]
    field_simp <;> ring
  rw [left,right] at E
  exact E.symm

theorem inverse_count_sum_le (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ):
    ((groupCount p U:ℝ)+1)*(∑ T∈U.powersetCard r,1/((groupCount p T:ℝ)+1))≤
      ((U.card+1).choose (r+1):ℝ):=by
  have E:=inverse_count_incidence U p r
  have Q:(∑ S∈U.powersetCard (r+1),groupHit p S)≤(U.card.choose (r+1):ℝ):=by
    calc
      _≤∑ S∈U.powersetCard (r+1),(1:ℝ):=by
        apply sum_le_sum
        intro S hS
        unfold groupHit
        split <;> norm_num
      _=_:=by simp
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,mul_one] at E
  have T:(∑ T∈U.powersetCard r,((groupCount p U:ℝ)+1)/((groupCount p T:ℝ)+1))=
      ((groupCount p U:ℝ)+1)*(∑ T∈U.powersetCard r,1/((groupCount p T:ℝ)+1)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro T hT
    ring
  rw [T] at E
  rw [Nat.choose_succ_succ,Nat.cast_add]
  linarith only [E,Q]

theorem inverse_count_average_le (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ)(hr:r≤U.card):
    subsetAvg U r (fun T=>1/((groupCount p T:ℝ)+1))≤
      ((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1)):=by
  have E:=inverse_count_sum_le U p r
  have C:0<(U.card.choose r:ℝ):=by exact_mod_cast Nat.choose_pos hr
  have A:0<(groupCount p U:ℝ)+1:=by positivity
  have R:0<(r:ℝ)+1:=by positivity
  have id:((U.card+1).choose (r+1):ℝ)*((r:ℝ)+1)=((U.card:ℝ)+1)*(U.card.choose r:ℝ):=by
    exact_mod_cast (Nat.succ_mul_choose_eq U.card r).symm
  unfold subsetAvg
  apply (div_le_div_iff₀ C (mul_pos A R)).mpr
  have Q:=mul_le_mul_of_nonneg_right E R.le
  nlinarith only [Q,id]

#print axioms inverse_count_incidence
#print axioms inverse_count_sum_le
#print axioms inverse_count_average_le
end
end HeterogeneousSure
end OrderValue
