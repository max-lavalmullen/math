import MathProofs.OrderValueSureSymmetry.GroupSecondReciprocal
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

/-- The third falling reciprocal moment is bounded by the two adjacent
second reciprocal moments, using exact deletion incidence. -/
theorem inverse_count_third_sum_le (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ):
    ((groupCount p U:ℝ)+3)*(∑ T∈U.powersetCard r,1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)*((groupCount p T:ℝ)+3)))≤
      (∑ T∈U.powersetCard r,1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)))+
      ∑ S∈U.powersetCard (r+1),1/(((groupCount p S:ℝ)+1)*((groupCount p S:ℝ)+2)):=by
  let f:Finset α→α→ℝ:=fun T i=>if p i then 1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)*((groupCount p T:ℝ)+3)) else 0
  have E:=sum_delete_incidence_weighted U r f
  have left:(∑ S∈U.powersetCard (r+1),∑ i∈S,f (S.erase i) i)≤∑ S∈U.powersetCard (r+1),1/(((groupCount p S:ℝ)+1)*((groupCount p S:ℝ)+2)):=by
    apply sum_le_sum
    intro S hS
    have eqG:(∑ i∈S,f (S.erase i) i)=(groupCount p S:ℝ)*(1/((groupCount p S:ℝ)*((groupCount p S:ℝ)+1)*((groupCount p S:ℝ)+2)))+(groupCount (fun i=>¬p i) S:ℝ)*0:=by
      apply group_sum p S
      · intro i hi hp
        simp only [f,if_pos hp,groupCount_erase_yes p S i hi hp]
        have pos:1≤groupCount p S:=card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩
        rw [Nat.cast_sub pos,Nat.cast_one,sub_add_cancel]
        ring
      · intro i hi hp
        simp [f,hp]
    rw [eqG]
    by_cases h:0<groupCount p S
    · have hR:0<(groupCount p S:ℝ):=by exact_mod_cast h
      rw [mul_zero,add_zero]
      have I:0<(groupCount p S:ℝ)+1:=by positivity
      have Eq:(groupCount p S:ℝ)*(1/((groupCount p S:ℝ)*((groupCount p S:ℝ)+1)*((groupCount p S:ℝ)+2)))=1/(((groupCount p S:ℝ)+1)*((groupCount p S:ℝ)+2)):=by field_simp [hR.ne',I.ne'] <;> ring
      exact Eq.le
    · have h0:groupCount p S=0:=by omega
      simp [h0]
  have right:(∑ T∈U.powersetCard r,∑ i∈U\T,f T i)=
      ((groupCount p U:ℝ)+3)*(∑ T∈U.powersetCard r,1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)*((groupCount p T:ℝ)+3)))-
      ∑ T∈U.powersetCard r,1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)):=by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro T ht
    have hs:T⊆U:=(mem_powersetCard.mp ht).1
    have count:groupCount p (U\T)=groupCount p U-groupCount p T:=by
      unfold groupCount
      have fs:(U\T).filter p=(U.filter p)\(T.filter p):=by ext i; simp;tauto
      rw [fs,card_sdiff (filter_subset_filter p hs)]
    have eqG:(∑ i∈U\T,f T i)=(groupCount p (U\T):ℝ)*(1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)*((groupCount p T:ℝ)+3)))+(groupCount (fun i=>¬p i) (U\T):ℝ)*0:=by
      apply group_sum p _
      · intro i hi hp; simp [f,hp]
      · intro i hi hp; simp [f,hp]
    rw [eqG,count,Nat.cast_sub (groupCount_mono p hs)]
    field_simp <;> ring
  rw [right] at E
  linarith only [left,E]


theorem inverse_count_third_average_le (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ)(hr:r≤U.card):
    subsetAvg U r (fun T=>1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)*((groupCount p T:ℝ)+3)))≤
      (((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))/
      ((((groupCount p U:ℝ)+1)*((groupCount p U:ℝ)+2)*((groupCount p U:ℝ)+3))*(((r:ℝ)+1)*((r:ℝ)+2)*((r:ℝ)+3))):=by
  let A:ℝ:=groupCount p U
  let J:ℝ:=(∑ T∈U.powersetCard r,1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)*((groupCount p T:ℝ)+3)))
  have P:0<A+1:=by dsimp [A];positivity
  have Q:0<A+2:=by dsimp [A];positivity
  have Q3:0<A+3:=by dsimp [A];positivity
  have C:0<(U.card.choose r:ℝ):=by exact_mod_cast Nat.choose_pos hr
  have R:0<(r:ℝ)+1:=by positivity
  have S:0<(r:ℝ)+2:=by positivity
  have S3:0<(r:ℝ)+3:=by positivity
  have second (k:ℕ):
      (A+1)*(A+2)*(∑ T∈U.powersetCard k,1/(((groupCount p T:ℝ)+1)*((groupCount p T:ℝ)+2)))≤
      ((U.card+2).choose (k+2):ℝ):=by
    have H:=inverse_count_second_sum_le U p k
    have M:=inverse_count_sum_le U p k
    have N:=inverse_count_sum_le U p (k+1)
    have L:=mul_le_mul_of_nonneg_left H P.le
    rw [mul_add] at L
    rw [Nat.choose_succ_succ,Nat.cast_add]
    dsimp [A] at *
    nlinarith only [L,M,N]
  have E:=inverse_count_third_sum_le U p r
  have L:=mul_le_mul_of_nonneg_left E (mul_pos P Q).le
  rw [mul_add] at L
  have B:(A+1)*(A+2)*(A+3)*J≤((U.card+3).choose (r+3):ℝ):=by
    rw [Nat.choose_succ_succ,Nat.cast_add]
    have M:=second r
    have N:=second (r+1)
    dsimp [A,J] at *
    nlinarith only [L,M,N]
  have id1:((U.card+1).choose (r+1):ℝ)*((r:ℝ)+1)=((U.card:ℝ)+1)*(U.card.choose r:ℝ):=by
    exact_mod_cast (Nat.succ_mul_choose_eq U.card r).symm
  have id2:((U.card+2).choose (r+2):ℝ)*((r:ℝ)+2)=((U.card:ℝ)+2)*((U.card+1).choose (r+1):ℝ):=by
    exact_mod_cast (Nat.succ_mul_choose_eq (U.card+1) (r+1)).symm
  have id3:((U.card+3).choose (r+3):ℝ)*((r:ℝ)+3)=((U.card:ℝ)+3)*((U.card+2).choose (r+2):ℝ):=by
    exact_mod_cast (Nat.succ_mul_choose_eq (U.card+2) (r+2)).symm
  have id4:((U.card+3).choose (r+3):ℝ)*(((r:ℝ)+1)*((r:ℝ)+2)*((r:ℝ)+3))=
      (((U.card:ℝ)+1)*((U.card:ℝ)+2)*((U.card:ℝ)+3))*(U.card.choose r:ℝ):=by
    calc
      _=(((U.card+3).choose (r+3):ℝ)*((r:ℝ)+3))*((r:ℝ)+2)*((r:ℝ)+1):=by ring
      _=((U.card:ℝ)+3)*(((U.card+2).choose (r+2):ℝ)*((r:ℝ)+2))*((r:ℝ)+1):=by rw [id3];ring
      _=((U.card:ℝ)+3)*((U.card:ℝ)+2)*(((U.card+1).choose (r+1):ℝ)*((r:ℝ)+1)):=by rw [id2];ring
      _=_:=by rw [id1];ring
  unfold subsetAvg
  change J/(U.card.choose r:ℝ)≤_/(((A+1)*(A+2)*(A+3))*(((r:ℝ)+1)*((r:ℝ)+2)*((r:ℝ)+3)))
  apply (div_le_div_iff₀ C (mul_pos (mul_pos (mul_pos P Q) Q3) (mul_pos (mul_pos R S) S3))).mpr
  calc
    _=((A+1)*(A+2)*(A+3)*J)*(((r:ℝ)+1)*((r:ℝ)+2)*((r:ℝ)+3)):=by ring
    _≤((U.card+3).choose (r+3):ℝ)*(((r:ℝ)+1)*((r:ℝ)+2)*((r:ℝ)+3)):=mul_le_mul_of_nonneg_right B (by positivity)
    _=_:=id4

#print axioms inverse_count_third_sum_le
#print axioms inverse_count_third_average_le
end
end HeterogeneousSure
end OrderValue
