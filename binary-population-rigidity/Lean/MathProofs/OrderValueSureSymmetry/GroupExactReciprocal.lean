import MathProofs.OrderValueSureSymmetry.GroupSubsetAverages
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {α:Type*}[DecidableEq α]

/-- Count those subsets containing no high label exactly. -/
theorem group_miss_powerset_card (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ):
    (U.powersetCard r).filter (fun T=>groupCount p T=0)=
      (U.filter (fun i=>¬p i)).powersetCard r:=by
  ext T
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hc⟩,hz⟩
    refine ⟨?_,hc⟩
    intro i hi
    refine mem_filter.mpr ⟨hs hi,?_⟩
    intro hp
    have H:0<groupCount p T:=card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩
    omega
  · rintro ⟨hs,hc⟩
    refine ⟨⟨fun i hi=>(mem_filter.mp (hs hi)).1,hc⟩,?_⟩
    unfold groupCount
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have H:=mem_filter.mp hi
    exact (mem_filter.mp (hs H.1)).2 H.2

theorem groupHit_sum_exact (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ):
    (∑ T∈U.powersetCard r,groupHit p T)=
      (U.card.choose r:ℝ)-((U.filter (fun i=>¬p i)).card.choose r:ℝ):=by
  have E:(∑ T∈U.powersetCard r,groupHit p T)=
      ∑ T∈U.powersetCard r,(1-(if groupCount p T=0 then (1:ℝ) else 0)):=by
    apply sum_congr rfl
    intro T ht
    unfold groupHit
    by_cases h:groupCount p T=0
    · simp [h]
    · have hp:0<groupCount p T:=by omega
      simp [hp,h]
  rw [E,sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,mul_one,←sum_filter,sum_const,nsmul_eq_mul,mul_one,group_miss_powerset_card,card_powersetCard]

theorem inverse_count_exact_average (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ)(hr:r≤U.card):
    subsetAvg U r (fun T=>1/((groupCount p T:ℝ)+1))=
      ((U.card:ℝ)+1)/(((groupCount p U:ℝ)+1)*((r:ℝ)+1))*
      (1-(((U.filter (fun i=>¬p i)).card.choose (r+1):ℝ)/((U.card+1).choose (r+1):ℝ))):=by
  have E:=inverse_count_incidence U p r
  rw [groupHit_sum_exact,sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,mul_one] at E
  have T:(∑ T∈U.powersetCard r,((groupCount p U:ℝ)+1)/((groupCount p T:ℝ)+1))=
      ((groupCount p U:ℝ)+1)*(∑ T∈U.powersetCard r,1/((groupCount p T:ℝ)+1)):=by
    rw [mul_sum];apply sum_congr rfl;intro T hT;ring
  rw [T] at E
  have Pascal:((U.card+1).choose (r+1):ℝ)=(U.card.choose r:ℝ)+(U.card.choose (r+1):ℝ):=by rw [Nat.choose_succ_succ,Nat.cast_add]
  have C:0<(U.card.choose r:ℝ):=by exact_mod_cast Nat.choose_pos hr
  have D:0<((U.card+1).choose (r+1):ℝ):=by exact_mod_cast Nat.choose_pos (show r+1≤U.card+1 by omega)
  have A:0<(groupCount p U:ℝ)+1:=by positivity
  have R:0<(r:ℝ)+1:=by positivity
  have id:((U.card+1).choose (r+1):ℝ)*((r:ℝ)+1)=((U.card:ℝ)+1)*(U.card.choose r:ℝ):=by
    exact_mod_cast (Nat.succ_mul_choose_eq U.card r).symm
  unfold subsetAvg
  let J:ℝ:=∑ T∈U.powersetCard r,1/((groupCount p T:ℝ)+1)
  let M:ℝ:=((U.filter (fun i=>¬p i)).card.choose (r+1):ℝ)
  let n:ℝ:=U.card
  let a:ℝ:=groupCount p U
  let c:ℝ:=U.card.choose r
  let b:ℝ:=(U.card+1).choose (r+1)
  have H:(a+1)*J=b-M:=by dsimp [a,J,b,M];linarith only [E,Pascal]
  have H2:b*((r:ℝ)+1)=(n+1)*c:=id
  change J/c=(n+1)/((a+1)*((r:ℝ)+1))*(1-M/b)
  have I:(n+1)/((a+1)*((r:ℝ)+1))=b/((a+1)*c):=by field_simp; nlinarith only [congrArg (fun x:ℝ=>(a+1)*x) H2]
  rw [I]
  have H3:J/c=(b-M)/((a+1)*c):=by field_simp;nlinarith only [congrArg (fun x:ℝ=>c*x) H]
  rw [H3]
  field_simp <;> ring

def noHitLow (l n j:ℕ):ℝ:=(l.choose j:ℝ)/(n.choose j:ℝ)

theorem noHitLow_difference (l n j:ℕ)(ln:l≤n)(jn:j≤n):
    noHitLow l (n+1) j-noHitLow l (n+1) (j+1)=
      ((n:ℝ)+1-(l:ℝ))/((n:ℝ)+1)*noHitLow l n j:=by
  have np:0<(n:ℝ)+1:=by positivity
  have J:0<(j:ℝ)+1:=by positivity
  have A:0<(n.choose j:ℝ):=by exact_mod_cast Nat.choose_pos jn
  have B:0<((n+1).choose j:ℝ):=by exact_mod_cast Nat.choose_pos (show j≤n+1 by omega)
  have C:0<((n+1).choose (j+1):ℝ):=by exact_mod_cast Nat.choose_pos (show j+1≤n+1 by omega)
  have id1:(n.choose j:ℝ)*((n:ℝ)+1)=((n+1).choose j:ℝ)*((n:ℝ)+1-(j:ℝ)):=by
    have H:=congrArg (fun x:ℕ=>(x:ℝ)) (Nat.choose_mul_succ_eq n j)
    push_cast [Nat.cast_sub (show j≤n+1 by omega)] at H
    exact H
  have id2:((n+1).choose (j+1):ℝ)*((j:ℝ)+1)=((n:ℝ)+1)*(n.choose j:ℝ):=by
    exact_mod_cast (Nat.succ_mul_choose_eq n j).symm
  have id3:(l.choose (j+1):ℝ)*((j:ℝ)+1)=(l.choose j:ℝ)*((l:ℝ)-(j:ℝ)):=by
    by_cases h:j≤l
    · have I:=Nat.choose_succ_right_eq l j
      have K:((l-j:ℕ):ℝ)=(l:ℝ)-(j:ℝ):=Nat.cast_sub h
      have H:=congrArg (fun x:ℕ=>(x:ℝ)) I
      push_cast [Nat.cast_sub h] at H
      exact H
    · rw [Nat.choose_eq_zero_of_lt (by omega: l<j),Nat.choose_eq_zero_of_lt (by omega:l<j+1)]
      norm_num
  have L:noHitLow l (n+1) j=(((n:ℝ)+1-(j:ℝ))/((n:ℝ)+1))*noHitLow l n j:=by
    unfold noHitLow
    field_simp
    nlinarith only [id1]
  have R:noHitLow l (n+1) (j+1)=(((l:ℝ)-(j:ℝ))/((n:ℝ)+1))*noHitLow l n j:=by
    unfold noHitLow
    field_simp
    have I:=congrArg (fun x:ℝ=>x*(l.choose (j+1):ℝ)) id2
    have K:=congrArg (fun x:ℝ=>x*((n+1).choose (j+1):ℝ)) id3
    nlinarith only [I,K]
  rw [L,R]
  ring

theorem noHitLow_sum (l n t:ℕ)(ln:l≤n)(tn:t≤n+1):
    (∑ j∈range t,noHitLow l n j)=
    ((n:ℝ)+1)/((n:ℝ)+1-(l:ℝ))*(1-noHitLow l (n+1) t):=by
  have pos:0<(n:ℝ)+1-(l:ℝ):=by
    have H:(l:ℝ)≤n:=by exact_mod_cast ln
    linarith
  induction t with
  |zero=> simp [noHitLow]
  |succ t ih=>
    rw [sum_range_succ,ih (by omega)]
    have I:=noHitLow_difference l n t ln (by omega)
    have E:((n:ℝ)+1)/((n:ℝ)+1-(l:ℝ))*(((n:ℝ)+1-(l:ℝ))/((n:ℝ)+1))=1:=by field_simp
    have J:=congrArg (fun x:ℝ=>((n:ℝ)+1)/((n:ℝ)+1-(l:ℝ))*x) I
    dsimp only at J
    rw [mul_sub,←mul_assoc,E,one_mul] at J
    linarith only [J]

#print axioms group_miss_powerset_card
#print axioms groupHit_sum_exact
#print axioms inverse_count_exact_average
#print axioms noHitLow_difference
#print axioms noHitLow_sum
end
end HeterogeneousSure
end OrderValue
