import MathProofs.OrderValueActiveSecondOrder.ThirdOrderPlateau
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Concavity converts the midpoint revealed excess bound into a bound
on the entire upper plateau, including its endpoint at the full set. -/
theorem effective_full_cap (a v:ℕ→ℝ)(x:ℝ)(m t r:ℕ)
    (ht:1≤t)(tr:t<r)(rm:r≤m)(xp:0<x)
    (ratio:(m:ℝ)-(r:ℝ)≤4*((r:ℝ)-(t:ℝ)))
    (tail:(m:ℝ)/2≤(m:ℝ)-(r:ℝ))
    (mono:Monotone a)(conc:∀ j,j+2≤m-1→a (j+2)+a j≤2*a (j+1))
    (veq:∀ s≤m,v s=∑ j∈range s,a j)(vn:∀ s≤m,0≤v s)(cross:x≤v t):
    let D:ℝ:=(∑ j∈range m,v (j+1))/x-((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)
    1/(t:ℝ)≤a (t-1)/x ∧ a (t-1)/x≤a (m-1)/x ∧
      a (m-1)/x-1/(t:ℝ)≤40*D/(m:ℝ)^2:=by
  dsimp only
  let D:ℝ:=(∑ j∈range m,v (j+1))/x-((m:ℝ)*((m:ℝ)+1)/(2*(t:ℝ))-((t:ℝ)-1)/2)
  let p:=a (t-1)/x
  let s:=a (r-1)/x
  let q:=a (m-1)/x
  let T:ℝ:=t
  let R:ℝ:=r
  let M:ℝ:=m
  have tp:0<T:=by dsimp [T];exact_mod_cast (show 0<t by omega)
  have mp:0<M:=by dsimp [M];exact_mod_cast (show 0<m by omega)
  have trp:0<R-T:=by apply sub_pos.mpr;dsimp [R,T];exact_mod_cast tr
  have gap:0≤M-R:=by apply sub_nonneg.mpr;dsimp [M,R];exact_mod_cast rm
  have bound:v t≤T*a (t-1):=by
    rw [veq t (by omega)]
    calc
      _≤∑ j∈range t,a (t-1):=sum_le_sum (fun j hj=>mono (by have J:=mem_range.mp hj;omega))
      _=_:=by simp [T,nsmul_eq_mul]
  have p0:1/T≤p:=by
    apply (le_div_iff₀ xp).mpr
    have H:x/T≤a (t-1):=(div_le_iff₀ tp).mpr (by nlinarith only [cross,bound])
    simpa [p,mul_comm,div_eq_mul_inv] using H
  have ps:p≤s:=div_le_div_of_nonneg_right (mono (by omega)) xp.le
  have sq:s≤q:=div_le_div_of_nonneg_right (mono (by omega)) xp.le
  have E:=late_increment_budget a v x m t r ht tr.le rm mono veq vn cross
  have E0:(M-R)*(M-R+1)/2*(s-1/T)≤D:=by
    apply (mul_le_mul_right xp).mp
    have I:(M-R)*(M-R+1)/2*(s-1/T)*x=(M-R)*(M-R+1)/2*(a (r-1)-x/T):=by dsimp [s];field_simp <;> ring
    have J:D*x=(∑ j∈range m,v (j+1))-x*(M*(M+1)/(2*T)-(T-1)/2):=by dsimp [D,M,T];field_simp <;> ring
    rw [I,J];exact E
  have sec:=concave_profile_cap a (t-1) (r-1) (m-1) (by omega) (by omega) conc
  rw [Nat.cast_sub ht,Nat.cast_sub (by omega:1≤r),Nat.cast_sub (by omega:1≤m)] at sec
  push_cast at sec
  have S:(R-T)*(q-s)≤(M-R)*(s-p):=by
    apply (mul_le_mul_right xp).mp
    dsimp [p,q,s]
    have I:(R-T)*(a (m-1)/x-a (r-1)/x)*x=(R-T)*(a (m-1)-a (r-1)):=by field_simp <;> ring
    have J:(M-R)*(a (r-1)/x-a (t-1)/x)*x=(M-R)*(a (r-1)-a (t-1)):=by field_simp <;> ring
    rw [I,J]
    dsimp [R,T,M];nlinarith only [sec]
  have S1:q-s≤4*(s-p):=by
    apply (mul_le_mul_left trp).mp
    nlinarith only [S,mul_le_mul_of_nonneg_right ratio (sub_nonneg.mpr ps)]
  have C:q-1/T≤5*(s-1/T):=by linarith only [p0,S1]
  have nonneg:0≤s-1/T:=sub_nonneg.mpr (p0.trans ps)
  have L:M^2/8≤(M-R)*(M-R+1)/2:=by
    nlinarith only [mul_nonneg gap (show 0≤(1:ℝ) by norm_num),
      mul_nonneg (sub_nonneg.mpr tail) (show 0≤M-R+M/2 by linarith)]
  have G:=mul_le_mul_of_nonneg_right L nonneg
  have final:q-1/T≤40*D/M^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos mp)).mpr
    nlinarith only [E0,G,mul_le_mul_of_nonneg_right C (sq_nonneg M)]
  exact ⟨p0,ps.trans sq,final⟩

#print axioms effective_full_cap
end
end HeterogeneousSure
end OrderValue
