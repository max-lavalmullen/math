import MathProofs.OrderValueSureSymmetry.SymmetryAsymptoticAlgebra
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

theorem group_numeric_lower (k:ℝ)(hk:20≤k):
    k^4-k^2/2-4*k-1/2≤
      (1-1/k^6)*(k^4-(k^2-1)/2-2*(k^4+1)/(k^3+1)-(k^4-k^3)/(k^3+1))-k^3/k^2:=by
  have kp:0<k:=by linarith
  have k1:1≤k:=by linarith
  have q:0≤1-1/k^6:=by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity)).mpr
    have H:=pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) k1 6
    simpa using H
  have R:(k^4+1)/(k^3+1)≤k:=by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [k1]
  have B:(k^4-k^3)/(k^3+1)≤k:=by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [kp,show 0≤k^3 by positivity]
  have E: k^4-(k^2-1)/2-3*k≤k^4-(k^2-1)/2-2*(k^4+1)/(k^3+1)-(k^4-k^3)/(k^3+1):=by
    have R2:2*(k^4+1)/(k^3+1)≤2*k:=by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left R (by norm_num)
    linarith only [R2,B]
  have W:=mul_le_mul_of_nonneg_left E q
  have J:(k^4-(k^2-1)/2-3*k)/k^6≤1:=by
    apply (div_le_one (by positivity)).mpr
    have P: k^4≤k^6:=by
      have K:1≤k^2:=by nlinarith only [sq_nonneg (k-1),k1]
      have T:=mul_le_mul_of_nonneg_left K (show 0≤k^4 by positivity)
      nlinarith only [T]
    nlinarith only [P,sq_nonneg (k-1),k1]
  have divE:k^3/k^2=k:=by field_simp;ring
  have ident:(1-1/k^6)*(k^4-(k^2-1)/2-3*k)=
      k^4-(k^2-1)/2-3*k-(k^4-(k^2-1)/2-3*k)/k^6:=by ring
  rw [ident] at W
  rw [divE]
  linarith only [W,J]

theorem group_numeric_positive (k:ℝ)(hk:20≤k):0<k^4-k^2/2-4*k-1/2:=by
  have P:0≤k*(k-20):=mul_nonneg (by linarith) (by linarith)
  have Q:0≤k^2*(k^2-1):=mul_nonneg (sq_nonneg _) (by nlinarith only [P,hk])
  nlinarith only [P,Q,hk]

/-- Turn the exact recurrence estimates into a strict second-order separation. -/
theorem group_numeric_retention (k R H:ℝ)(hk:20≤k)(Rp:0<R)
    (D:k^4-k^2/2-4*k-1/2≤(k^4+1)*(k^4+2)*(R-H))
    (Ru:R≤5/2+1/(2*k^2)):
    2/5-2/(5*k^2)<k^4*(1-H/R):=by
  have kp:0<k:=by linarith
  have Dp:=group_numeric_positive k hk
  let N:ℝ:=(k^4+1)*(k^4+2)
  let A:ℝ:=k^4-k^2/2-4*k-1/2
  let C:ℝ:=5/2+1/(2*k^2)
  have Np:0<N:=by positivity
  have Cp:0<C:=by positivity
  have A0:0≤A:=Dp.le
  have E:A/(N*C)≤(R-H)/R:=by
    apply (div_le_div_iff₀ (mul_pos Np Cp) Rp).mpr
    have U:=mul_le_mul_of_nonneg_left Ru A0
    have D2:=mul_le_mul_of_nonneg_right D Cp.le
    change A≤N*(R-H) at D
    change R≤C at Ru
    change A*R≤(R-H)*(N*C)
    change A*R≤A*C at U
    change A*C≤N*(R-H)*C at D2
    nlinarith only [U,D2]
  have E2:=mul_le_mul_of_nonneg_left E (show 0≤k^4 by positivity)
  have S:=heterogeneous_strict_numeric k hk
  change 2/5-2/(5*k^2)<k^4*A/(N*C) at S
  rw [mul_div_assoc] at S
  have E3:(R-H)/R=1-H/R:=by rw [sub_div,div_self Rp.ne']
  change k^4*(A/(N*C))≤k^4*((R-H)/R) at E2
  rw [E3] at E2
  exact S.trans_le E2

#print axioms group_numeric_lower
#print axioms group_numeric_positive
#print axioms group_numeric_retention
end
end HeterogeneousSure
end OrderValue
