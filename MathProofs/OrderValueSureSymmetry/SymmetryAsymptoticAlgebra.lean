import MathProofs.OrderValueActiveCounts.AllActiveAsymptotic
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- Uniform second-order constraint on the repeated-lower comparison.
The square is the AM-GM inequality for the ideal cutoff and the remaining
polynomial is nonnegative even before imposing integer cutoffs. -/
theorem repeated_scaled_second_order (m j:ℕ)(hm:4≤m)(hj:j≤m)
    (z:ℝ)(hz:4≤z)(hmz:(m:ℝ)=z^2):
    (m:ℝ)*loss m j≤2/5-2/(5*z):=by
  rw [loss_closed _ _ hj]
  push_cast
  let a:ℝ:=j
  let b:ℝ:=m
  have ab:a≤b:=by dsimp [a,b];exact_mod_cast hj
  have b4:4≤b:=by dsimp [b];exact_mod_cast hm
  have a0:0≤a:=by dsimp [a];positivity
  have z0:0<z:=by linarith
  have C:0<(5*b+10)*a+4*b+6:=by positivity
  have B:0<b+1:=by positivity
  have K:0≤a*(2*b-a+1):=by
    apply mul_nonneg a0
    linarith
  change b*(a*(2*b-a+1)/((b+1)*((5*b+10)*a+4*b+6)))≤_
  have step:b*(a*(2*b-a+1)/((b+1)*((5*b+10)*a+4*b+6)))≤
      a*(2*b-a+1)/((5*b+10)*a+4*b+6):=by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (mul_pos B C) C).mpr
    have H:=mul_nonneg K C.le
    nlinarith only [H]
  apply step.trans
  rw [show (2/5:ℝ)-2/(5*z)=(2*z-2)/(5*z) by field_simp;ring]
  apply (div_le_div_iff₀ C (by positivity)).mpr
  change b=z^2 at hmz
  rw [hmz]
  have ident:(2*z-2)*((5*z^2+10)*a+4*z^2+6)-a*(2*z^2-a+1)*(5*z)=
      5*z*(a-z)^2+(15*z-20)*a+(3*z-8)*z^2+12*(z-1):=by ring
  have n1:0≤5*z*(a-z)^2:=by positivity
  have n2:0≤(15*z-20)*a:=mul_nonneg (by linarith) a0
  have n3:0≤(3*z-8)*z^2:=mul_nonneg (by linarith) (sq_nonneg _)
  have n4:0≤12*(z-1):=by linarith
  linarith only [ident,n1,n2,n3,n4]

/-- At each fourth-power horizon k≥20 the explicit heterogeneous lower
estimate already exceeds the entire repeated-lower second-order bound. -/
theorem heterogeneous_strict_numeric (k:ℝ)(hk:20≤k):
    2/5-2/(5*k^2) <
      k^4*(k^4-k^2/2-4*k-1/2)/((k^4+1)*(k^4+2)*(5/2+1/(2*k^2))):=by
  have kp:0<k:=by linarith
  have k2:0<k^2:=by positivity
  rw [show (2/5:ℝ)-2/(5*k^2)=(2*k^2-2)/(5*k^2) by field_simp;ring]
  rw [show (5/2:ℝ)+1/(2*k^2)=(5*k^2+1)/(2*k^2) by field_simp;ring]
  rw [show (k^4+1)*(k^4+2)*((5*k^2+1)/(2*k^2))=
      ((k^4+1)*(k^4+2)*(5*k^2+1))/(2*k^2) by ring]
  rw [div_div_eq_mul_div]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have H:0<3*k^2-40*k-33:=by nlinarith only [mul_nonneg (show 0≤k by linarith) (show 0≤k-20 by linarith),hk]
  have A:0<k^8*(3*k^2-40*k-33):=mul_pos (by positivity) H
  have C:0≤24*k^2-14:=by nlinarith only [sq_nonneg (k-20),hk]
  have B:0≤k^4*(24*k^2-14):=mul_nonneg (by positivity) C
  have D:0≤16*k^2:=by positivity
  nlinarith only [A,B,D]

#print axioms repeated_scaled_second_order
#print axioms heterogeneous_strict_numeric
end
end HeterogeneousSure
end OrderValue
