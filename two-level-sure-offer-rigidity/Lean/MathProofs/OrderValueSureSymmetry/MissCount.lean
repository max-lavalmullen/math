import MathProofs.OrderValueSureSymmetry.GroupSubsetAverages
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
variable {α:Type*}[DecidableEq α]

def groupMiss (p:α→Prop)[DecidablePred p](S:Finset α):ℝ:=if groupCount p S=0 then 1 else 0

theorem miss_count_average (U:Finset α)(p:α→Prop)[DecidablePred p](r:ℕ):
    subsetAvg U r (groupMiss p)=((groupCount (fun i=>¬p i) U).choose r:ℝ)/(U.card.choose r:ℝ):=by
  classical
  unfold subsetAvg
  have E:(U.powersetCard r).filter (fun T=>groupCount p T=0)=(U.filter (fun i=>¬p i)).powersetCard r:=by
    ext T
    simp only [mem_filter,mem_powersetCard,groupCount,card_eq_zero]
    constructor
    · rintro ⟨⟨hs,hc⟩,hz⟩
      refine ⟨?_,hc⟩
      intro i hi
      refine mem_filter.mpr ⟨hs hi,?_⟩
      intro hp
      have H:i∈T.filter p:=mem_filter.mpr ⟨hi,hp⟩
      rw [hz] at H
      exact notMem_empty _ H
    · rintro ⟨hs,hc⟩
      refine ⟨⟨fun i hi=>(mem_filter.mp (hs hi)).1,hc⟩,?_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact (mem_filter.mp (hs (mem_filter.mp hi).1)).2 (mem_filter.mp hi).2
  congr 1
  unfold groupMiss
  rw [←sum_filter]
  rw [E]
  simp [groupCount]

def chooseRatio (m b r:ℕ):ℝ:=(b.choose r:ℝ)/(m.choose r:ℝ)

theorem chooseRatio_step (m b r:ℕ)(hb:b≤m)(hr:r<m):
    ((m:ℝ)-r)*chooseRatio m b (r+1)=((b:ℝ)-r)*chooseRatio m b r:=by
  by_cases rb:r≤b
  · have c0:0<(m.choose r:ℝ):=by exact_mod_cast Nat.choose_pos hr.le
    have c1:0<(m.choose (r+1):ℝ):=by exact_mod_cast Nat.choose_pos (show r+1≤m by omega)
    have E: (m.choose (r+1):ℝ)*((r:ℝ)+1)=(m.choose r:ℝ)*((m:ℝ)-r):=by
      have H:=congrArg (fun x:ℕ=>(x:ℝ)) (Nat.choose_succ_right_eq m r)
      push_cast [Nat.cast_sub hr.le] at H
      exact H
    have D: (b.choose (r+1):ℝ)*((r:ℝ)+1)=(b.choose r:ℝ)*((b:ℝ)-r):=by
      have H:=congrArg (fun x:ℕ=>(x:ℝ)) (Nat.choose_succ_right_eq b r)
      push_cast [Nat.cast_sub rb] at H
      exact H
    unfold chooseRatio
    field_simp [c0.ne',c1.ne']
    have K:(m.choose r:ℝ)*((m:ℝ)-r)*(b.choose (r+1):ℝ)=
        (m.choose (r+1):ℝ)*(b.choose r:ℝ)*((b:ℝ)-r):=by
      rw [←E,mul_assoc,mul_comm ((r:ℝ)+1),D]
      ring
    linear_combination K
  · unfold chooseRatio
    rw [Nat.choose_eq_zero_of_lt (by omega : b<r+1),Nat.choose_eq_zero_of_lt (by omega : b<r)]
    simp

theorem chooseRatio_weighted_telescope (m b:ℕ)(hb:b≤m)(r:ℕ)(hr:r≤m):
    ((m:ℝ)-b+1)*(∑ j∈range (r+1),chooseRatio m b j)=
    (m:ℝ)+1-((m:ℝ)-r)*chooseRatio m b (r+1):=by
  induction r with
  | zero=>
    simp [chooseRatio]
    by_cases h:m=0
    · subst m; simp at hb; subst b; norm_num
    · have hM:(m:ℝ)≠0:=by exact_mod_cast h
      field_simp [hM] <;> ring
  | succ r ih=>
    rw [sum_range_succ,mul_add,ih (by omega)]
    by_cases eq:r+1=m
    · have R: (r:ℝ)+1=m:=by exact_mod_cast eq
      have Z:((m:ℝ)-b)*chooseRatio m b (r+1)=0:=by
        by_cases bm:b=m
        · simp [bm]
        · unfold chooseRatio
          rw [eq,Nat.choose_eq_zero_of_lt (by omega : b<m)]
          simp
      push_cast
      have q1:(m:ℝ)-(r:ℝ)=1:=by linarith
      have q0:(m:ℝ)-((r:ℝ)+1)=0:=by linarith
      rw [q1,q0]
      linarith only [Z]
    · have E:=chooseRatio_step m b (r+1) hb (by omega)
      push_cast at E ⊢
      linarith only [E]

theorem chooseRatio_sum (m b:ℕ)(hb:b≤m):
    (∑ j∈range m,chooseRatio m b (j+1))=(b:ℝ)/((m:ℝ)-b+1):=by
  have E:=chooseRatio_weighted_telescope m b hb m le_rfl
  have h:0≤(m:ℝ)-(b:ℝ):=by exact sub_nonneg.mpr (by exact_mod_cast hb)
  have T:(∑ j∈range (m+1),chooseRatio m b j)=1+∑ j∈range m,chooseRatio m b (j+1):=by
    rw [sum_range_succ',show chooseRatio m b 0=1 by simp [chooseRatio]]
    ring
  rw [T,sub_self,zero_mul,sub_zero] at E
  apply (eq_div_iff (by linarith : (m:ℝ)-b+1≠0)).mpr
  linarith only [E]

#print axioms miss_count_average
#print axioms chooseRatio_step
#print axioms chooseRatio_sum
end
end HeterogeneousSure
end OrderValue
