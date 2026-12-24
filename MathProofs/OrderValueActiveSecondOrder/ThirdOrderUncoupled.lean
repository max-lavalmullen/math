import MathProofs.OrderValueActiveSecondOrder.ThirdOrderTradeoff
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1500000

/-- The third-order slack bound can eliminate the base excess itself.
Selecting a mesoscopic rank k so that its coefficient is nonnegative
leaves a deterministic lower bound on the joint budget. -/
theorem third_order_uncoupled_budget (m t k z q y a D S:ℝ)
    (mp:0<m)(tp:0<t)(kp:0≤k)(kt:k≤t)(tm:t≤m)(zp:0<z)(z2:z^2=m)
    (qn:0≤q)(yn:0≤y)(yq:y≤2*q/3)
    (cross:k/t-y*(k*(k+1)/2)≤t*(a-1/t))
    (tail:(m-t)*(m-t+1)/2*(a-1/t)≤D)
    (budget:z*q/5+D/(5*z^3)≤S)
    (meso:((m-t)*(m-t+1)/2)*k*(k+1)≤3*z^4*t):
    ((m-t)*(m-t+1)/2)*k/(5*z^3*t^2)≤S:=by
  let F:ℝ:=(m-t)*(m-t+1)/2
  have Fn:0≤F:=by
    dsimp [F]
    have I:0≤m-t:=sub_nonneg.mpr tm
    positivity
  have kkn:0≤k*(k+1)/2:=by positivity
  have H:=mul_le_mul_of_nonneg_right yq kkn
  have J:k/t-(2*q/3)*(k*(k+1)/2)≤t*(a-1/t):=by linarith only [H,cross]
  have T:(k/t-(2*q/3)*(k*(k+1)/2))/t≤a-1/t:=(div_le_iff₀ tp).mpr (by nlinarith only [J])
  have L:=mul_le_mul_of_nonneg_left T Fn
  change F*(a-1/t)≤D at tail
  have U:=L.trans tail
  have P:=div_le_div_of_nonneg_right U (show 0≤5*z^3 by positivity)
  have E:F*((k/t-(2*q/3)*(k*(k+1)/2))/t)/(5*z^3)=F*k/(5*z^3*t^2)-q*(F*k*(k+1)/(15*z^3*t)):=by field_simp <;> ring
  rw [E] at P
  change F*k*(k+1)≤3*z^4*t at meso
  have U1:F*k*(k+1)/(15*z^3*t)≤z/5:=by
    apply (div_le_iff₀ (by positivity)).mpr
    convert meso using 1
    ring
  have Q1:=mul_le_mul_of_nonneg_left U1 qn
  change F*k/(5*z^3*t^2)≤S
  nlinarith only [P,Q1,budget]

#print axioms third_order_uncoupled_budget
end
end HeterogeneousSure
end OrderValue
