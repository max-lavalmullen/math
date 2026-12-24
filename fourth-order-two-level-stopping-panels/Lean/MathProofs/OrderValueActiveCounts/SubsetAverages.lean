import MathProofs.OrderValueActiveCounts.DeletionIncidence
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

def subsetAvg (U:Finset α)(r:ℕ)(f:Finset α→ℝ):ℝ:=
  (∑ T ∈ U.powersetCard r,f T)/(U.card.choose r:ℝ)

theorem subsetAvg_zero (U:Finset α)(f:Finset α→ℝ):subsetAvg U 0 f=f ∅:=by simp [subsetAvg]
theorem subsetAvg_full (U:Finset α)(f:Finset α→ℝ):subsetAvg U U.card f=f U:=by simp [subsetAvg,powersetCard_self]

theorem subsetAvg_recurrence (U:Finset α)(r:ℕ)(hr:r+1≤U.card)(f g:Finset α→ℝ)
    (rec:∀ T∈U.powersetCard (r+1),((r+1:ℕ):ℝ)*f T=(((r+1:ℕ):ℝ)*g T+∑ i∈T,f (T.erase i))):
    subsetAvg U (r+1) f=subsetAvg U (r+1) g+subsetAvg U r f:=by
  have K:(∑ T∈U.powersetCard (r+1),((r+1:ℕ):ℝ)*f T)=
      (∑ T∈U.powersetCard (r+1),(((r+1:ℕ):ℝ)*g T+∑ i∈T,f (T.erase i))):=sum_congr rfl rec
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_delete_incidence] at K
  let a:ℝ:=U.card.choose (r+1)
  let b:ℝ:=U.card.choose r
  let c:ℝ:=((r+1:ℕ):ℝ)
  let d:ℝ:=((U.card-r:ℕ):ℝ)
  have ap:0<a:=by dsimp [a];exact_mod_cast Nat.choose_pos hr
  have bp:0<b:=by dsimp [b];exact_mod_cast Nat.choose_pos (show r≤U.card by omega)
  have cp:0<c:=by dsimp [c];positivity
  have E:a*c=b*d:=by
    dsimp [a,b,c,d]
    exact_mod_cast Nat.choose_succ_right_eq U.card r
  change c*(∑ T∈U.powersetCard (r+1),f T)=c*(∑ T∈U.powersetCard (r+1),g T)+d*(∑ T∈U.powersetCard r,f T) at K
  unfold subsetAvg
  change (∑ T∈U.powersetCard (r+1),f T)/a=(∑ T∈U.powersetCard (r+1),g T)/a+(∑ T∈U.powersetCard r,f T)/b
  have W:((∑ T∈U.powersetCard (r+1),f T)-(∑ T∈U.powersetCard (r+1),g T))*b=
      (∑ T∈U.powersetCard r,f T)*a:=by
    apply mul_left_cancel₀ cp.ne'
    linear_combination b*K - (∑ T∈U.powersetCard r,f T)*E
  have J:((∑ T∈U.powersetCard (r+1),f T)-(∑ T∈U.powersetCard (r+1),g T))/a=
    (∑ T∈U.powersetCard r,f T)/b:=(div_eq_div_iff ap.ne' bp.ne').mpr W
  rw [sub_div] at J
  linarith only [J]

/-- A uniformly random size-r subset has the same average per-label
payoff as the full set. -/
theorem subsetAvg_sum (U:Finset α)(hne:U.Nonempty)(r:ℕ)(hr:r≤U.card)(x:α→ℝ):
    subsetAvg U r (fun T=>∑ i∈T,x i)=(r:ℝ)*average x U:=by
  induction r with
  | zero=>simp [subsetAvg_zero]
  | succ r ih =>
    have prev:r≤U.card:=by omega
    have H:=ih prev
    have E: (∑ T∈U.powersetCard (r+1),∑ i∈T,x i)=
        (∑ T∈U.powersetCard r,∑ i∈U\T,x i):=
      sum_delete_incidence_weighted U r (fun _ i=>x i)
    have W:(∑ T∈U.powersetCard r,∑ i∈U\T,x i)=
        (U.card.choose r:ℝ)*(∑ i∈U,x i)-(∑ T∈U.powersetCard r,∑ i∈T,x i):=by
      calc
        _=∑ T∈U.powersetCard r,((∑ i∈U,x i)-(∑ i∈T,x i)):=by
          apply sum_congr rfl
          intro T hT
          have J:=sum_sdiff (f:=x) (mem_powersetCard.mp hT).1
          linarith only [J]
        _=_:=by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard]
    rw [W] at E
    let a:ℝ:=U.card.choose (r+1)
    let b:ℝ:=U.card.choose r
    let m:ℝ:=U.card
    have ap:0<a:=by dsimp [a];exact_mod_cast Nat.choose_pos hr
    have bp:0<b:=by dsimp [b];exact_mod_cast Nat.choose_pos prev
    have mp:0<m:=by dsimp [m];exact_mod_cast card_pos.mpr hne
    have I:a*((r:ℝ)+1)=b*(m-(r:ℝ)):=by
      dsimp [a,b,m]
      have K:((U.card.choose (r+1):ℕ):ℝ)*((r+1:ℕ):ℝ)=((U.card.choose r:ℕ):ℝ)*((U.card-r:ℕ):ℝ):=by exact_mod_cast Nat.choose_succ_right_eq U.card r
      rw [Nat.cast_sub prev,Nat.cast_succ] at K
      exact K
    unfold subsetAvg average at H ⊢
    push_cast
    change (∑ T∈U.powersetCard r,∑ i∈T,x i)/b=(r:ℝ)*((∑ i∈U,x i)/m) at H
    change (∑ T∈U.powersetCard (r+1),∑ i∈T,x i)/a=((r:ℝ)+1)*((∑ i∈U,x i)/m)
    change (∑ T∈U.powersetCard (r+1),∑ i∈T,x i)=b*(∑ i∈U,x i)-(∑ T∈U.powersetCard r,∑ i∈T,x i) at E
    rw [E]
    have K:(∑ T∈U.powersetCard r,∑ i∈T,x i)*m=(r:ℝ)*(∑ i∈U,x i)*b:=by
      field_simp [bp.ne',mp.ne'] at H
      nlinarith only [H]
    field_simp [ap.ne',mp.ne']
    linear_combination -(K) + (∑ i∈U,x i)*(-I)

#print axioms subsetAvg_recurrence
#print axioms subsetAvg_sum
end
end HeterogeneousSure
end OrderValue
