import MathProofs.OrderValueActiveSecondOrder.Crossing
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section

/- A deficient early rank cannot hide in a nearly optimal rank total:
monotonicity of the average slope propagates the deficiency to every
preceding rank, giving this quantitative bound. -/
set_option maxHeartbeats 1000000 in
theorem early_rank_shape (g v:ℕ→ℝ)(x:ℝ)(m t r:ℕ)(hm:1≤m)(ht:t≤m)(hr:1≤r)(hrt:r<t)
    (gc:∀ j:ℕ,1≤j → j≤m → g j≤x)(gv:∀ j:ℕ,1≤j → j≤m → g j≤v j)
    (rank:∀ j k:ℕ,1≤j → j≤k → k≤m → (k:ℝ)*v j≤(j:ℝ)*v k)
    (pre:∀ j:ℕ,1≤j → j<t → v j≤x):
    ((r:ℝ)+1)/2*((r:ℝ)*x/((t:ℝ)-1)-v r)≤
      ((m:ℝ)+1-(t:ℝ)/2)*x-∑ j∈range m,g (j+1):=by
  let h:=t-1
  have hp:0<h:=by omega
  have rh:r≤h:=by omega
  have hmH:h≤m:=by omega
  have hrp:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hhp:0<(h:ℝ):=by exact_mod_cast hp
  have hc:(h:ℝ)=(t:ℝ)-1:=by dsimp [h];rw [Nat.cast_sub (by omega : 1≤t)];norm_num
  have S1:(∑ j∈range r,g (j+1))≤(v r/(r:ℝ))*((r:ℝ)*((r:ℝ)+1)/2):=by
    calc
      _≤∑ j∈range r,((j:ℝ)+1)*v r/(r:ℝ):=by
        apply sum_le_sum;intro j hj
        have jr:j+1≤r:=by have J:=mem_range.mp hj;omega
        have H:=rank (j+1) r (by omega) jr (by omega)
        have G:=mul_le_mul_of_nonneg_left (gv (j+1) (by omega) (by omega)) hrp.le
        push_cast at H G
        apply (le_div_iff₀ hrp).mpr
        nlinarith only [H,G]
      _=(v r/(r:ℝ))*(∑ j∈range r,((j:ℝ)+1)):=by rw [mul_sum];apply sum_congr rfl;intro j _;ring
      _=_:=by rw [sum_positive_rank]
  have Split:(∑ j∈range h,g (j+1))=(∑ j∈range r,g (j+1))+(∑ j∈range (h-r),g (r+j+1)):=by
    have E:=sum_range_add (fun j=>g (j+1)) r (h-r)
    rw [Nat.add_sub_of_le rh] at E
    exact E
  have Rsplit:(∑ j∈range h,((j:ℝ)+1))=(∑ j∈range r,((j:ℝ)+1))+(∑ j∈range (h-r),((r:ℝ)+(j:ℝ)+1)):=by
    have E:=sum_range_add (fun j:ℕ=>(j:ℝ)+1) r (h-r)
    rw [Nat.add_sub_of_le rh] at E
    push_cast at E
    exact E
  have tail:(∑ j∈range (h-r),((r:ℝ)+(j:ℝ)+1))=((h:ℝ)*((h:ℝ)+1)-(r:ℝ)*((r:ℝ)+1))/2:=by
    rw [sum_positive_rank,sum_positive_rank] at Rsplit
    linarith
  have S2:(∑ j∈range (h-r),g (r+j+1))≤(x/(h:ℝ))*(((h:ℝ)*((h:ℝ)+1)-(r:ℝ)*((r:ℝ)+1))/2):=by
    rw [←tail,mul_sum]
    apply sum_le_sum;intro j hj
    have jh:r+j+1≤h:=by have J:=mem_range.mp hj;omega
    have H:=rank (r+j+1) h (by omega) jh hmH
    have G:=mul_le_mul_of_nonneg_left (gv (r+j+1) (by omega) (by omega)) hhp.le
    have P:=mul_le_mul_of_nonneg_left (pre h (by omega) (by omega)) (show 0≤((r+j+1:ℕ):ℝ) by positivity)
    push_cast at H G P
    apply (mul_le_mul_right hhp).mp
    have I:(x/(h:ℝ)*((r:ℝ)+(j:ℝ)+1))*(h:ℝ)=x*((r:ℝ)+(j:ℝ)+1):=by field_simp <;> ring
    rw [I];nlinarith only [H,G,P]
  have Split2:(∑ j∈range m,g (j+1))=(∑ j∈range h,g (j+1))+(∑ j∈range (m-h),g (h+j+1)):=by
    have E:=sum_range_add (fun j=>g (j+1)) h (m-h)
    rw [Nat.add_sub_of_le hmH] at E;exact E
  have S3:(∑ j∈range (m-h),g (h+j+1))≤((m:ℝ)-(h:ℝ))*x:=by
    calc
      _≤∑ j∈range (m-h),x:=by apply sum_le_sum;intro j hj;exact gc _ (by omega) (by have J:=mem_range.mp hj;omega)
      _=_:=by simp [nsmul_eq_mul,Nat.cast_sub hmH]
  rw [Split2,Split,←hc]
  have I1:v r/(r:ℝ)*((r:ℝ)*((r:ℝ)+1)/2)=v r*((r:ℝ)+1)/2:=by field_simp <;> ring
  have I2:x/(h:ℝ)*(((h:ℝ)*((h:ℝ)+1)-(r:ℝ)*((r:ℝ)+1))/2)=x*((h:ℝ)+1)/2-((r:ℝ)+1)/2*((r:ℝ)*x/(h:ℝ)):=by field_simp <;> ring
  rw [I1] at S1;rw [I2] at S2
  have teq:(t:ℝ)=(h:ℝ)+1:=by linarith only [hc]
  rw [teq]
  nlinarith only [S1,S2,S3]

/- A surplus slope at a late rank propagates through all later ranks. -/
set_option maxHeartbeats 1000000 in
theorem late_rank_shape (v:ℕ→ℝ)(x:ℝ)(m t r:ℕ)(ht:1≤t)(tr:t≤r)(rm:r≤m)
    (vn:∀ j:ℕ,1≤j → j≤m → 0≤v j)
    (rank:∀ j k:ℕ,1≤j → j≤k → k≤m → (k:ℝ)*v j≤(j:ℝ)*v k)(vt:x≤v t):
    (v r/(r:ℝ)-x/(t:ℝ))*((m:ℝ)*((m:ℝ)+1)-((r:ℝ)-1)*(r:ℝ))/2≤
      (∑ j∈range m,v (j+1))-x*((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2):=by
  let h:=t-1
  let k:=r-1
  have hk:h≤k:=by omega
  have km:k≤m:=by omega
  have tp:0<(t:ℝ):=by exact_mod_cast (show 0<t by omega)
  have rp:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hc:(h:ℝ)=(t:ℝ)-1:=by dsimp [h];rw [Nat.cast_sub ht];norm_num
  have kc:(k:ℝ)=(r:ℝ)-1:=by dsimp [k];rw [Nat.cast_sub (by omega : 1≤r)];norm_num
  have S1:0≤∑ j∈range h,v (j+1):=by
    apply sum_nonneg;intro j hj;exact vn _ (by omega) (by have J:=mem_range.mp hj;omega)
  have split (a d:ℕ)(ad:a≤d):
      (∑ j∈range d,v (j+1))=(∑ j∈range a,v (j+1))+(∑ j∈range (d-a),v (a+j+1)):=by
    have E:=sum_range_add (fun j=>v (j+1)) a (d-a)
    rw [Nat.add_sub_of_le ad] at E;exact E
  have ranktail (a d:ℕ)(ad:a≤d):
      (∑ j∈range (d-a),((a:ℝ)+(j:ℝ)+1))=((d:ℝ)*((d:ℝ)+1)-(a:ℝ)*((a:ℝ)+1))/2:=by
    have E:=sum_range_add (fun j:ℕ=>(j:ℝ)+1) a (d-a)
    rw [Nat.add_sub_of_le ad] at E
    push_cast at E
    rw [sum_positive_rank,sum_positive_rank] at E
    linarith
  have S2:(x/(t:ℝ))*(((k:ℝ)*((k:ℝ)+1)-(h:ℝ)*((h:ℝ)+1))/2)≤∑ j∈range (k-h),v (h+j+1):=by
    rw [←ranktail h k hk,mul_sum]
    apply sum_le_sum;intro j hj
    have jm:h+j+1≤m:=by have J:=mem_range.mp hj;omega
    have jt:t≤h+j+1:=by omega
    have H:=rank t (h+j+1) ht jt jm
    have P:=mul_le_mul_of_nonneg_left vt (show 0≤((h+j+1:ℕ):ℝ) by positivity)
    push_cast at H P
    apply (mul_le_mul_right tp).mp
    have I:(x/(t:ℝ)*((h:ℝ)+(j:ℝ)+1))*(t:ℝ)=x*((h:ℝ)+(j:ℝ)+1):=by field_simp <;> ring
    rw [I];nlinarith only [H,P]
  have S3:(v r/(r:ℝ))*(((m:ℝ)*((m:ℝ)+1)-(k:ℝ)*((k:ℝ)+1))/2)≤∑ j∈range (m-k),v (k+j+1):=by
    rw [←ranktail k m km,mul_sum]
    apply sum_le_sum;intro j hj
    have jm:k+j+1≤m:=by have J:=mem_range.mp hj;omega
    have jr:r≤k+j+1:=by omega
    have H:=rank r (k+j+1) (by omega) jr jm
    push_cast at H
    apply (mul_le_mul_right rp).mp
    have I:(v r/(r:ℝ)*((k:ℝ)+(j:ℝ)+1))*(r:ℝ)=v r*((k:ℝ)+(j:ℝ)+1):=by field_simp <;> ring
    rw [I];nlinarith only [H]
  rw [split k m km,split h k hk]
  rw [hc,kc] at S2
  rw [kc] at S3
  have I:x*((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)=x/(t:ℝ)*(((m:ℝ)*((m:ℝ)+1)-((t:ℝ)-1)*(t:ℝ))/2):=by field_simp <;> ring
  rw [I]
  nlinarith only [S1,S2,S3]

#print axioms early_rank_shape
#print axioms late_rank_shape
end
end HeterogeneousSure
end OrderValue
