import MathProofs.OrderValueActiveSecondOrder.ThirdOrderProfile
import MathProofs.OrderValueSureSymmetry.GroupGapSum
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- A monotone increment profile is discretely convex. The prefix after
rank k lies below the chord joining its values at k and s. -/
theorem rank_prefix_chord (a v:ℕ → ℝ)(m k r s:ℕ)(kr:k≤r)(rs:r≤s)(sm:s≤m)
    (mono:Monotone a)(veq:∀ r≤m,v r=∑ j∈range r,a j):
    ((s:ℝ)-(k:ℝ))*v r≤((s:ℝ)-(r:ℝ))*v k+((r:ℝ)-(k:ℝ))*v s:=by
  have E1:=sum_range_add a k (r-k)
  rw [Nat.add_sub_of_le kr,←veq r (rs.trans sm),←veq k (kr.trans (rs.trans sm))] at E1
  have E2:=sum_range_add a r (s-r)
  rw [Nat.add_sub_of_le rs,←veq s sm,←veq r (rs.trans sm)] at E2
  have L:(∑ j∈range (r-k),a (k+j))≤((r:ℝ)-(k:ℝ))*a r:=by
    calc
      _≤∑ j∈range (r-k),a r:=sum_le_sum (fun j hj=>mono (by have J:=mem_range.mp hj;omega))
      _=_:=by simp [nsmul_eq_mul,Nat.cast_sub kr]
  have U:((s:ℝ)-(r:ℝ))*a r≤∑ j∈range (s-r),a (r+j):=by
    calc
      _=∑ j∈range (s-r),a r:=by simp [nsmul_eq_mul,Nat.cast_sub rs]
      _≤_:=sum_le_sum (fun j _=>mono (by omega))
  have L':v r-v k≤((r:ℝ)-(k:ℝ))*a r:=by linarith only [L,E1]
  have U':((s:ℝ)-(r:ℝ))*a r≤v s-v r:=by linarith only [U,E2]
  have sr:0≤(s:ℝ)-(r:ℝ):=sub_nonneg.mpr (by exact_mod_cast rs)
  have rk:0≤(r:ℝ)-(k:ℝ):=sub_nonneg.mpr (by exact_mod_cast kr)
  have X:=mul_le_mul_of_nonneg_left L' sr
  have Y:=mul_le_mul_of_nonneg_left U' rk
  nlinarith only [X,Y]

/-- Every early deficit forces a persistent loss of hidden stopping value
along the convex profile, not only a later overslope. -/
theorem hidden_chord_budget (a g v:ℕ → ℝ)(x y:ℝ)(m t k:ℕ)
    (t2:2≤t)(tm:t≤m)(k1:1≤k)(kt:k<t-1)(xp:0<x)
    (mono:Monotone a)(veq:∀ r≤m,v r=∑ j∈range r,a j)
    (upper:∀ j∈range k,a j≤((j:ℝ)+1)*y)
    (gc:∀ r:ℕ,1≤r  →  r≤m  →  g r≤x)(gv:∀ r:ℕ,1≤r  →  r≤m  →  g r≤v r)
    (rank:∀ r s:ℕ,1≤r  →  r≤s  →  s≤m  →  (s:ℝ)*v r≤(r:ℝ)*v s)
    (pre:v (t-1)<x):
    (((t:ℝ)-(k:ℝ))/2)*((k:ℝ)*x/((t:ℝ)-1)-y*((k:ℝ)*((k:ℝ)+1)/2))≤
      x*((m:ℝ)+1-(t:ℝ)/2)-∑ j∈range m,g (j+1):=by
  let s:=t-1
  have sp:0<s:=by dsimp [s];omega
  have sm:s≤m:=by dsimp [s];omega
  have ks:k<s:=kt
  have spR:0<(s:ℝ):=by exact_mod_cast sp
  have ksR:(k:ℝ)<s:=by exact_mod_cast ks
  have early:v k≤y*((k:ℝ)*((k:ℝ)+1)/2):=by
    rw [veq k (by omega)]
    calc
      _≤∑ j∈range k,((j:ℝ)+1)*y:=sum_le_sum upper
      _=_:=by rw [←sum_mul,sum_positive_rank];ring
  let gap:ℝ:=(k:ℝ)*x/(s:ℝ)-y*((k:ℝ)*((k:ℝ)+1)/2)
  let w (j:ℕ):ℝ:=x*min 1 (1/(s:ℝ)*((j:ℝ)+1))-g (j+1)
  have nonneg:∀ j∈range m,0≤w j:=by
    intro j hj
    have H:j+1≤m:=by have J:=mem_range.mp hj;omega
    by_cases rs:j+1≤s
    · have R:=rank (j+1) s (by omega) rs sm
      have U:=gv (j+1) (by omega) H
      have J:((j:ℝ)+1)/(s:ℝ)≤1:=(div_le_one spR).mpr (by exact_mod_cast rs)
      have V:min 1 (1/(s:ℝ)*((j:ℝ)+1))=((j:ℝ)+1)/(s:ℝ):=by rw [show (1/(s:ℝ))*((j:ℝ)+1)=((j:ℝ)+1)/(s:ℝ) by ring,min_eq_right J]
      have T:g (j+1)≤x*(((j:ℝ)+1)/(s:ℝ)):=by
        apply (mul_le_mul_right spR).mp
        have E:x*(((j:ℝ)+1)/(s:ℝ))*(s:ℝ)=((j:ℝ)+1)*x:=by field_simp;ring
        rw [E]
        push_cast at R
        nlinarith only [R,mul_le_mul_of_nonneg_right U spR.le,mul_le_mul_of_nonneg_left pre.le (show 0≤(j:ℝ)+1 by positivity)]
      dsimp [w];rw [V];linarith
    · have J:1≤((j:ℝ)+1)/(s:ℝ):=(le_div_iff₀ spR).mpr (by simpa only [one_mul] using (show (s:ℝ)≤(j:ℝ)+1 by exact_mod_cast (show s≤j+1 by omega)))
      have V:min 1 (1/(s:ℝ)*((j:ℝ)+1))=1:=by rw [show (1/(s:ℝ))*((j:ℝ)+1)=((j:ℝ)+1)/(s:ℝ) by ring,min_eq_left J]
      have T:=gc (j+1) (by omega) H
      dsimp [w];rw [V,mul_one];linarith
  have chord:∀ r:ℕ,k≤r → r≤s → ((s:ℝ)-(r:ℝ))/((s:ℝ)-(k:ℝ))*gap≤w (r-1):=by
    intro r kr rs
    have R:=rank_prefix_chord a v m k r s kr rs sm mono veq
    have gt:0<(s:ℝ)-(k:ℝ):=sub_pos.mpr ksR
    have sr:0≤(s:ℝ)-(r:ℝ):=by apply sub_nonneg.mpr;exact_mod_cast rs
    have rk:0≤(r:ℝ)-(k:ℝ):=by apply sub_nonneg.mpr;exact_mod_cast kr
    have E:=mul_le_mul_of_nonneg_left early sr
    have F:=mul_le_mul_of_nonneg_left pre.le rk
    have G:=gv r (by omega) (rs.trans sm)
    have G':=((mul_le_mul_left gt).mpr G)
    have V:1/(s:ℝ)*(r:ℝ)≤1:=by rw [show 1/(s:ℝ)*(r:ℝ)=(r:ℝ)/(s:ℝ) by ring];exact (div_le_one spR).mpr (by exact_mod_cast rs)
    have rc:((r-1:ℕ):ℝ)+1=r:=by rw [Nat.cast_sub (by omega :1≤r)];ring
    dsimp [w]
    rw [rc,min_eq_right V,show r-1+1=r by omega]
    apply (mul_le_mul_right gt).mp
    have E1:((s:ℝ)-(r:ℝ))/((s:ℝ)-(k:ℝ))*gap*((s:ℝ)-(k:ℝ))=((s:ℝ)-(r:ℝ))*gap:=by field_simp
    rw [E1]
    dsimp [gap]
    have I:((s:ℝ)-(r:ℝ))*((k:ℝ)*x/(s:ℝ))+
        ((r:ℝ)-(k:ℝ))*x=((s:ℝ)-(k:ℝ))*(x*(1/(s:ℝ)*(r:ℝ))):=by field_simp;ring
    nlinarith only [R,E,F,G',I]
  have part:(∑ j∈Ico (k-1) s,w j)≤∑ j∈range m,w j:=by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj;have J:=mem_Ico.mp hj;exact mem_range.mpr (by omega)
    · intro j hj _;exact nonneg j hj
  have lower:(∑ j∈Ico (k-1) s,((s:ℝ)-((j:ℝ)+1))/((s:ℝ)-(k:ℝ))*gap)≤∑ j∈Ico (k-1) s,w j:=by
    apply sum_le_sum
    intro j hj
    have J:=mem_Ico.mp hj
    have H:=chord (j+1) (by omega) (by omega)
    simpa only [Nat.cast_succ,Nat.add_sub_cancel] using H
  have ld:s-(k-1)=s-k+1:=by omega
  have Sum:(∑ j∈Ico (k-1) s,((s:ℝ)-((j:ℝ)+1))/((s:ℝ)-(k:ℝ))*gap)=
      (((s:ℝ)-(k:ℝ)+1)/2)*gap:=by
    rw [sum_Ico_eq_sum_range,ld]
    have kc:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw [Nat.cast_sub k1];norm_num
    simp only [Nat.cast_add,kc]
    rw [←sum_mul,←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
    have SU:(∑ i∈range (s-k+1),((k:ℝ)-1+(i:ℝ)+1))=
        ((s-k+1:ℕ):ℝ)*(k:ℝ)+(∑ i∈range (s-k+1),(i:ℝ)):=by
      calc
        _=∑ i∈range (s-k+1),((k:ℝ)+(i:ℝ)):=by apply sum_congr rfl;intros;ring
        _=_:=by simp [sum_add_distrib,nsmul_eq_mul]
    rw [SU]
    have SR:(∑ i∈range (s-k+1),(i:ℝ))=((s-k+1:ℕ):ℝ)*(((s-k+1:ℕ):ℝ)-1)/2:=by
      have J:=sum_positive_rank (s-k+1)
      rw [sum_add_distrib] at J;simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at J
      linarith only [J]
    rw [SR,Nat.cast_add,Nat.cast_sub ks.le,Nat.cast_one]
    field_simp [show (s:ℝ)-(k:ℝ)≠0 by linarith]
    ring
  rw [Sum] at lower
  have T:=lower.trans part
  dsimp [w] at T
  rw [sum_sub_distrib,←mul_sum,sum_capped_rank m s sp sm] at T
  have cs:(s:ℝ)=(t:ℝ)-1:=by dsimp [s];rw [Nat.cast_sub (by omega :1≤t)];norm_num
  rw [cs] at T
  dsimp [gap] at T
  rw [cs] at T
  convert T using 1 <;> ring

#print axioms rank_prefix_chord
#print axioms hidden_chord_budget
end
end HeterogeneousSure
end OrderValue
