import Mathlib.Tactic
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- A small base excess forces excess revealed-rank slope: the two costs
cannot simultaneously vanish faster than at the intermediate horizon scale. -/
theorem third_order_tradeoff (m t k z q y a D S:ℝ)
    (mp:0<m)(tp:0<t)(kp:1≤k)(kt:k≤t)(tm:t≤m/2)(zp:0<z)(z2:z^2=m)
    (qn:0≤q)(yn:0≤y)(yq:y≤2*q/3)(Dn:0≤D)
    (cross:k/t-y*(k*(k+1)/2)≤t*(a-1/t))
    (tail:(m-t)*(m-t+1)/2*(a-1/t)≤D)
    (budget:z*q/5+D/(5*z^3)≤S):
    min (3*z/(20*k*t)) (k*z/(80*t^2))≤S:=by
  have k0:0<k:=by linarith
  by_cases large:3/(4*k*t)≤q
  · have H:=mul_le_mul_of_nonneg_left large zp.le
    have E:z*(3/(4*k*t))/5=3*z/(20*k*t):=by field_simp <;> ring
    have D0:0≤D/(5*z^3):=by positivity
    apply (min_le_left _ _).trans
    rw [←E]
    linarith only [H,budget,D0]
  · have L:q≤3/(4*k*t):=le_of_not_ge large
    have Q:y≤1/(2*k*t):=by
      have J: (2:ℝ)/3*(3/(4*k*t))=1/(2*k*t):=by field_simp <;> ring
      rw [←J];linarith only [yq,L]
    have I:k*(k+1)/2≤k^2:=by nlinarith only [kp,mul_nonneg (sub_nonneg.mpr kp) k0.le]
    have A:y*(k*(k+1)/2)≤y*k^2:=mul_le_mul_of_nonneg_left I yn
    have B:y*k^2≤k/(2*t):=by
      have H:=mul_le_mul_of_nonneg_right Q (sq_nonneg k)
      have E:1/(2*k*t)*k^2=k/(2*t):=by field_simp <;> ring
      rwa [E] at H
    have C:k/(2*t^2)≤a-1/t:=by
      apply (mul_le_mul_right tp).mp
      have E:k/(2*t^2)*t=k/(2*t):=by field_simp <;> ring
      rw [E]
      have I:k/t=2*(k/(2*t)):=by ring
      rw [I] at cross
      nlinarith only [A,B,cross]
    have M:m^2/8≤(m-t)*(m-t+1)/2:=by
      have J:=mul_nonneg (sub_nonneg.mpr tm) (show 0≤(m-t)+m/2 by linarith)
      nlinarith only [J,mp,tp,tm]
    have w0:0≤k/(2*t^2):=by positivity
    have a0:0≤a-1/t:=w0.trans C
    have H:=mul_le_mul_of_nonneg_right M a0
    have I:=mul_le_mul_of_nonneg_left C (show 0≤m^2/8 by positivity)
    have U:m^2/8*(k/(2*t^2))≤D:=I.trans (H.trans tail)
    have E:(m^2/8*(k/(2*t^2)))/(5*z^3)=k*z/(80*t^2):=by rw [←z2];field_simp <;> ring
    have P:=div_le_div_of_nonneg_right U (show 0≤5*z^3 by positivity)
    rw [E] at P
    apply (min_le_right _ _).trans
    have q0:0≤z*q/5:=by positivity
    linarith only [P,budget,q0]

/-- Choosing k on the square-root-of-crossing scale forces a positive
correction to the second-order deficit. The sharp coefficient is not claimed. -/
theorem third_order_budget_scale (t k z w S:ℝ)(tp:0<t)(kp:1≤k)(zp:0<z)(wp:0<w)
    (w2:w^2=z)(tz:t≤z)(klo:w/2≤k)(khi:k≤w)
    (h:min (3*z/(20*k*t)) (k*z/(80*t^2))≤S):
    1/(160*w)≤S:=by
  have k0:0<k:=by linarith
  apply le_trans _ h
  apply le_min
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have T:=mul_le_mul_of_nonneg_left tz k0.le
    have Q:=mul_le_mul_of_nonneg_right khi zp.le
    have J:20*k*t≤20*w*z:=by nlinarith only [T,Q]
    have H:20*w*z≤3*z*(160*w):=by nlinarith only [mul_nonneg wp.le zp.le]
    simpa using J.trans H
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have T:t^2≤z^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr tz) (show 0≤z+t by positivity)]
    have I:=mul_le_mul_of_nonneg_right klo (show 0≤z*w by positivity)
    have J:(80:ℝ)*z^2≤k*z*(160*w):=by rw [←w2] at *;nlinarith only [I]
    nlinarith only [T,J]

#print axioms third_order_tradeoff
#print axioms third_order_budget_scale
end
end HeterogeneousSure
end OrderValue
