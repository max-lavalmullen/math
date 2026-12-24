import MathProofs.OrderValueSureSymmetry.GroupGapAverage
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

theorem sum_succ_cast (z:ℕ):(∑ j∈range z,((j:ℝ)+1))=(z:ℝ)*((z:ℝ)+1)/2:=by
  induction z with
  | zero=>simp
  | succ z ih=>rw [sum_range_succ,ih];push_cast;ring

theorem sum_capped_rank (m z:ℕ)(hz:0<z)(hm:z≤m):
    (∑ j∈range m,min (1:ℝ) ((1/(z:ℝ))*((j:ℝ)+1)))=(m:ℝ)-((z:ℝ)-1)/2:=by
  have zp:0<(z:ℝ):=by exact_mod_cast hz
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le hm
  rw [sum_range_add]
  have low:(∑ j∈range z,min (1:ℝ) (1/(z:ℝ)*((j:ℝ)+1)))=
      (1/(z:ℝ))*(∑ j∈range z,((j:ℝ)+1)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have H: (j:ℝ)+1≤z:=by exact_mod_cast (show j+1≤z from Nat.succ_le_of_lt (mem_range.mp hj))
    apply min_eq_right
    rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (div_le_one zp).mpr H
  have high:(∑ j∈range t,min (1:ℝ) (1/(z:ℝ)*(((z+j:ℕ):ℝ)+1)))=(t:ℝ):=by
    calc
      _=∑ j∈range t,(1:ℝ):=by
        apply sum_congr rfl
        intro j hj
        apply min_eq_left
        rw [one_div,mul_comm,←div_eq_mul_inv]
        apply (le_div_iff₀ zp).mpr
        push_cast
        linarith [show 0≤(j:ℝ) from Nat.cast_nonneg j]
      _=_:=by simp
  rw [low,high,sum_succ_cast]
  push_cast
  field_simp
  ring

theorem sum_small_count (m z:ℕ)(hz:0<z)(A:ℝ)(a0:0≤A):
    (∑ j∈range m,if (1/(z:ℝ))*((j:ℝ)+1)≤2 then A else 0)≤2*(z:ℝ)*A:=by
  have zp:0<(z:ℝ):=by exact_mod_cast hz
  have E:(range m).filter (fun j:ℕ=>(1/(z:ℝ))*((j:ℝ)+1)≤2)=range (min m (2*z)):=by
    ext j
    simp only [mem_filter,mem_range,lt_min_iff]
    rw [one_div,mul_comm,←div_eq_mul_inv,div_le_iff₀ zp]
    constructor
    · rintro ⟨hm,h⟩
      have N:j+1≤2*z:=by exact_mod_cast h
      exact ⟨hm,by omega⟩
    · rintro ⟨hm,h⟩
      have N:j+1≤2*z:=by omega
      exact ⟨hm,by exact_mod_cast N⟩
  rw [←sum_filter,E]
  simp
  apply mul_le_mul_of_nonneg_right _ a0
  exact_mod_cast min_le_right m (2*z)

theorem groupGap_sum_lower (U:Finset α)(p:α→Prop)[DecidablePred p]
    (q:ℝ)(q0:0≤q)(z:ℕ)(hz:0<z)(hm:z≤U.card):
    q*((U.card:ℝ)-((z:ℝ)-1)/2-2*((U.card:ℝ)+1)/((groupCount p U:ℝ)+1)
         -(groupCount (fun i=>¬p i) U:ℝ)/((groupCount p U:ℝ)+1))-
      (groupCount p U:ℝ)/(z:ℝ)≤
      ∑ j∈range U.card,subsetAvg U (j+1) (groupGap q (1/(z:ℝ)) (j+1) p):=by
  let m:=U.card
  let a:=groupCount p U
  let b:=groupCount (fun i=>¬p i) U
  let s:ℝ:=1/(z:ℝ)
  have ab:a+b=m:=groupCount_add p U
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have zp:0<(z:ℝ):=by exact_mod_cast hz
  have ap:0<(a:ℝ)+1:=by positivity
  have s0:0≤s:=by positivity
  have K:(∑ j∈range m,(q*min 1 (s*((j:ℝ)+1))-
        (if s*((j:ℝ)+1)≤2 then q*s*((m:ℝ)+1)/((a:ℝ)+1) else 0)-
        q*subsetAvg U (j+1) (groupMiss p)-s*(a:ℝ)/(m:ℝ)))≤
        ∑ j∈range m,subsetAvg U (j+1) (groupGap q s (j+1) p):=by
    apply sum_le_sum
    intro j hj
    have hr:j+1≤U.card:=Nat.succ_le_of_lt (mem_range.mp hj)
    simpa only [Nat.cast_succ] using groupGap_avg_lower U p q s q0 s0 (j+1) hr (by omega)
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul,card_range] at K
  have M:(∑ j∈range m,min 1 (s*((j:ℝ)+1)))=(m:ℝ)-((z:ℝ)-1)/2:=sum_capped_rank m z hz hm
  rw [M] at K
  have At:0≤q*s*((m:ℝ)+1)/((a:ℝ)+1):=by positivity
  have C:=sum_small_count m z hz (q*s*((m:ℝ)+1)/((a:ℝ)+1)) At
  change (∑ j∈range m,if s*((j:ℝ)+1)≤2 then q*s*((m:ℝ)+1)/((a:ℝ)+1) else 0)≤_ at C
  have CE:2*(z:ℝ)*(q*s*((m:ℝ)+1)/((a:ℝ)+1))=q*(2*((m:ℝ)+1)/((a:ℝ)+1)):=by dsimp [s];field_simp;ring
  rw [CE] at C
  have MISS:(∑ j∈range m,subsetAvg U (j+1) (groupMiss p))=(b:ℝ)/((a:ℝ)+1):=by
    have H:(∑ j∈range m,subsetAvg U (j+1) (groupMiss p))=∑ j∈range m,chooseRatio m b (j+1):=by
      apply sum_congr rfl
      intro j hj
      exact miss_count_average U p (j+1)
    rw [H,chooseRatio_sum m b (by omega)]
    have E:(m:ℝ)=(a:ℝ)+b:=by exact_mod_cast ab.symm
    rw [E,add_sub_cancel_right]
  rw [MISS] at K
  have D:(m:ℝ)*(s*(a:ℝ)/(m:ℝ))=(a:ℝ)/(z:ℝ):=by dsimp [s];field_simp;ring
  rw [D] at K
  linarith only [K,C]

#print axioms sum_capped_rank
#print axioms sum_small_count
#print axioms groupGap_sum_lower
end
end HeterogeneousSure
end OrderValue
