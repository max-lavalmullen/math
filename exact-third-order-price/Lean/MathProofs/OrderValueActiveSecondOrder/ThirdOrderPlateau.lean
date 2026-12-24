import MathProofs.OrderValueActiveSecondOrder.ThirdOrderProfile
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Revealed slack controls an increment at any later rank, not merely
at the first crossing. This is the effective cap for the full profile. -/
theorem late_increment_budget (a v:ℕ→ℝ)(x:ℝ)(m t r:ℕ)(ht:1≤t)(tr:t≤r)(rm:r≤m)
    (mono:Monotone a)(veq:∀ s≤m,v s=∑ j∈range s,a j)
    (vn:∀ s≤m,0≤v s)(cross:x≤v t):
    ((m:ℝ)-(r:ℝ))*((m:ℝ)-(r:ℝ)+1)/2*(a (r-1)-x/(t:ℝ))≤
      (∑ j∈range m,v (j+1))-x*((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2):=by
  let h:=t-1
  let k:=r-1
  have hm:h≤m:=by omega
  have hk:k≤m:=by omega
  have hc:(h:ℝ)=(t:ℝ)-1:=by dsimp [h];rw [Nat.cast_sub ht];norm_num
  have kc:(k:ℝ)=(r:ℝ)-1:=by dsimp [k];rw [Nat.cast_sub (by omega :1≤r)];norm_num
  have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have bound:(∑ j∈range t,a j)≤(t:ℝ)*a (t-1):=by
    calc
      _≤∑ j∈range t,a (t-1):=sum_le_sum (fun j hj=>mono (by have J:=mem_range.mp hj;omega))
      _=_:=by simp [nsmul_eq_mul]
  have at0:x/(t:ℝ)≤a (t-1):=(div_le_iff₀ tp).mpr (by rw [veq t (tr.trans rm)] at cross;nlinarith only [cross,bound])
  have ar:x/(t:ℝ)≤a (r-1):=at0.trans (mono (by omega))
  let p:ℝ:=a (r-1)-x/(t:ℝ)
  have V (s:ℕ)(ts:t≤s)(sm:s≤m):
      x/(t:ℝ)*(s:ℝ)+((s-r:ℕ):ℝ)*p≤v s:=by
    have split:=sum_range_add a t (s-t)
    rw [Nat.add_sub_of_le ts,←veq s sm,←veq t (ts.trans sm)] at split
    have T:(∑ j∈range (s-t),(x/(t:ℝ)+ (if r≤t+j then p else 0)))≤∑ j∈range (s-t),a (t+j):=by
      apply sum_le_sum;intro j hj
      by_cases Z:r≤t+j
      · rw [if_pos Z];dsimp [p];have J:=mono (show r-1≤t+j by omega);linarith
      · rw [if_neg Z,add_zero];exact at0.trans (mono (by omega))
    have R:(∑ j∈range (s-t),(if r≤t+j then p else 0))=((s-r:ℕ):ℝ)*p:=by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      congr 1
      -- This interval is exactly the terminal ranks r,...,s-1.
      have E:(range (s-t)).filter (fun j=>r≤t+j)=Ico (r-t) (s-t):=by
        ext j;simp [mem_Ico];omega
      rw [E,Nat.card_Ico]
      congr 1;omega
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,R,Nat.cast_sub ts] at T
    have X:(t:ℝ)*(x/(t:ℝ))=x:=by field_simp
    nlinarith only [split,T,cross,X]
  have Split:=sum_range_add (fun j=>v (j+1)) h (m-h)
  rw [Nat.add_sub_of_le hm] at Split
  have pre:0≤∑ j∈range h,v (j+1):=sum_nonneg (fun j hj=>vn _ (by have J:=mem_range.mp hj;omega))
  have post:(∑ j∈range (m-h),(x/(t:ℝ)*((h+j+1:ℕ):ℝ)+((h+j+1-r:ℕ):ℝ)*p))≤∑ j∈range (m-h),v (h+j+1):=by
    apply sum_le_sum;intro j hj
    exact V _ (by dsimp [h];omega) (by have J:=mem_range.mp hj;omega)
  -- Sums of the linear base and the post-r overslope have closed forms.
  have baseSum:(∑ j∈range (m-h),((h+j+1:ℕ):ℝ))=(m:ℝ)*((m:ℝ)+1)/2-(h:ℝ)*((h:ℝ)+1)/2:=by
    have E:=sum_range_add (fun j:ℕ=>((j:ℝ)+1)) h (m-h)
    rw [Nat.add_sub_of_le hm,sum_positive_rank,sum_positive_rank] at E
    push_cast at E ⊢
    linarith only [E]
  have overSum:(∑ j∈range (m-h),((h+j+1-r:ℕ):ℝ))=((m:ℝ)-(r:ℝ))*((m:ℝ)-(r:ℝ)+1)/2:=by
    have hkr:h≤k:=by dsimp [h,k];omega
    have ek:(m-h)=(k-h)+(m-k):=by omega
    rw [ek,sum_range_add]
    have zero:(∑ j∈range (k-h),((h+j+1-r:ℕ):ℝ))=0:=by
      apply sum_eq_zero;intro j hj
      have J:=mem_range.mp hj
      rw [show h+j+1-r=0 by dsimp [k] at J;omega,Nat.cast_zero]
    have one:(∑ j∈range (m-k),((h+(k-h+j)+1-r:ℕ):ℝ))=∑ j∈range (m-k),(j:ℝ):=by
      apply sum_congr rfl;intro j hj
      congr 1;dsimp [k];omega
    rw [zero,zero_add,one]
    have S:=sum_positive_rank (m-k)
    rw [sum_add_distrib] at S
    simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at S
    rw [Nat.cast_sub hk,kc] at S
    linarith only [S] -- normalized polynomial identity
  rw [sum_add_distrib,←mul_sum,baseSum,←sum_mul,overSum,hc] at post
  rw [Split]
  dsimp [p] at post
  have E:x/(t:ℝ)*((m:ℝ)*((m:ℝ)+1)/2-((t:ℝ)-1)*((t:ℝ)-1+1)/2)=
      x*((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2):=by field_simp;ring
  rw [E] at post
  linarith only [pre,post]

/-- Secant slopes decrease for a discretely concave sequence. This bounds
the largest surplus from the late averaged increment. -/
theorem concave_profile_cap (a:ℕ→ℝ)(t s m:ℕ)(ts:t<s)(sm:s≤m)
    (conc:∀ j,j+2≤m→a (j+2)+a j≤2*a (j+1)):
    ((s:ℝ)-(t:ℝ))*(a m-a s)≤((m:ℝ)-(s:ℝ))*(a s-a t):=by
  by_cases eq:s=m
  · subst m;simp
  have sl:s<m:=lt_of_le_of_ne sm eq
  let p (j:ℕ):ℝ:=a (j+1)-a j
  have anti:∀ i j:ℕ,i≤j→j<m→p j≤p i:=by
    intro i j ij
    induction j,ij using Nat.le_induction with
    | base=>intro _;rfl
    | succ j ij ih=>
      intro jm
      have H:=conc j (by omega)
      have I:p (j+1)≤p j:=by dsimp [p];linarith only [H]
      exact I.trans (ih (by omega))
  have tel (i n:ℕ):(∑ j∈range n,p (i+j))=a (i+n)-a i:=by
    induction n with
    | zero=>simp
    | succ n ih=>rw [sum_range_succ,ih];dsimp [p];simp only [Nat.add_succ];ring
  have L:((s:ℝ)-(t:ℝ))*p s≤a s-a t:=by
    rw [←show (∑ j∈range (s-t),p (t+j))=a s-a t from by rw [tel,Nat.add_sub_of_le ts.le]]
    calc
      _=∑ j∈range (s-t),p s:=by simp [nsmul_eq_mul,Nat.cast_sub ts.le]
      _≤_:=sum_le_sum (fun j hj=>anti (t+j) s (by have J:=mem_range.mp hj;omega) sl)
  have U:a m-a s≤((m:ℝ)-(s:ℝ))*p s:=by
    rw [←show (∑ j∈range (m-s),p (s+j))=a m-a s from by rw [tel,Nat.add_sub_of_le sm]]
    calc
      _≤∑ j∈range (m-s),p s:=sum_le_sum (fun j hj=>anti s (s+j) (by omega) (by have J:=mem_range.mp hj;omega))
      _=_:=by simp [nsmul_eq_mul,Nat.cast_sub sm]
  have st:0≤(s:ℝ)-(t:ℝ):=sub_nonneg.mpr (by exact_mod_cast ts.le)
  have ms:0≤(m:ℝ)-(s:ℝ):=sub_nonneg.mpr (by exact_mod_cast sm)
  have X:=mul_le_mul_of_nonneg_left L ms
  have Y:=mul_le_mul_of_nonneg_left U st
  nlinarith only [X,Y]

#print axioms late_increment_budget
#print axioms concave_profile_cap
end
end HeterogeneousSure
end OrderValue
