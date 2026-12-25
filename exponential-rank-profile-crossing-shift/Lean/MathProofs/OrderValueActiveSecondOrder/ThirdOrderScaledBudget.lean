import MathProofs.OrderValueActiveSecondOrder.ThirdOrderExactData
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Eliminate the transient from the simultaneous hidden, revealed and
price budgets. All coefficients are scaled to finite nonzero limits. -/
theorem exact_scaled_budget (m:ℕ)(z w b delta K lam:ℝ)
    (Q:ExactThirdOrderData m z b delta K lam)(zp:0<z)(wp:0<w)(w2:w^2=z)(lp:0<lam)
    (k:ℕ)(t2:2 ≤ Q.t)(k1:1 ≤ k)(kt:k<Q.t-1)(cp:0<Q.cap):
    let s:ℝ:=1-Q.Y/Q.cap-(k:ℝ)/((m:ℝ)-(k:ℝ))
    let S:ℝ:=delta*((5/2)*(((m:ℝ)+1)*((m:ℝ)+2))/(m:ℝ)^2+90*K/z)-b
    let C:ℝ:=((Q.t:ℝ)-(k:ℝ))/(2*z)
    let E:ℝ:=lam*((m:ℝ)-(Q.t:ℝ))*((m:ℝ)-(Q.t:ℝ)+1)/(2*z^3*(Q.t:ℝ))
    0 ≤ s → 
    (C+E)*(w*(k:ℝ)*(Q.p-Q.baseline-Q.cap)+w^2*Q.cap*((∑ j∈range k,s^(j+1))/w))+
       C*w*(k:ℝ)*(1/((Q.t:ℝ)-1)-Q.p)+(5*lam/2)*(w^3*Q.Y) ≤ w*S:=by
  dsimp only
  intro s0
  let T:ℝ:=Q.t
  let C:ℝ:=(T-(k:ℝ))/(2*z)
  let E:ℝ:=lam*((m:ℝ)-T)*((m:ℝ)-T+1)/(2*z^3*T)
  let s:ℝ:=1-Q.Y/Q.cap-(k:ℝ)/((m:ℝ)-(k:ℝ))
  have Tp:0<T:=by dsimp [T];exact_mod_cast (show 0<Q.t by omega)
  have ktR:(k:ℝ) ≤ T:=by dsimp [T];exact_mod_cast (show k ≤ Q.t by omega)
  have tmR:T ≤ (m:ℝ):=by dsimp [T];exact_mod_cast Q.tmax
  have Cn:0 ≤ C:=div_nonneg (sub_nonneg.mpr ktR) (by positivity)
  have En:0 ≤ E:=by
    dsimp [E]
    exact div_nonneg (mul_nonneg (mul_nonneg lp.le (sub_nonneg.mpr tmR)) (by linarith)) (by positivity)
  obtain ⟨P,Pn,J,H,R⟩:=Q.transient k t2 k1 kt cp s0
  have S:=mul_le_mul_of_nonneg_left Q.bound wp.le
  have H1:C*w*(P+(k:ℝ)*(1/(T-1)-Q.p)) ≤ w*(Q.A/z):=by
    have V:=mul_le_mul_of_nonneg_right H (show 0 ≤ w/z by positivity)
    have I: ((T-(k:ℝ))/2)*(P+(k:ℝ)*(1/(T-1)-Q.p))*(w/z)=C*w*(P+(k:ℝ)*(1/(T-1)-Q.p)):=by dsimp [C];ring
    rw [I] at V
    convert V using 1
    ring
  have R1:E*w*P ≤ w*(lam*(Q.D/z^3)):=by
    have V:=mul_le_mul_of_nonneg_right R (show 0 ≤ w*lam/z^3 by positivity)
    have I:((m:ℝ)-T)*((m:ℝ)-T+1)/2*P/T*(w*lam/z^3)=E*w*P:=by dsimp [E];ring
    rw [I] at V
    convert V using 1
    ring
  have J1:w*(k:ℝ)*(Q.p-Q.baseline-Q.cap)+w^2*Q.cap*((∑ j∈range k,s^(j+1))/w) ≤ w*P:=by
    have V:=mul_le_mul_of_nonneg_left J wp.le
    have I:w^2*Q.cap*((∑ j∈range k,s^(j+1))/w)=w*Q.cap*(∑ j∈range k,s^(j+1)):=by field_simp <;> ring
    rw [I]
    nlinarith only [V]
  have J2:=mul_le_mul_of_nonneg_left J1 (add_nonneg Cn En)
  have Q1:(5*lam/2)*(w^3*Q.Y) ≤ w*(lam*z*Q.q):=by
    have V:=mul_le_mul_of_nonneg_left Q.Ycost (show 0 ≤ w*lam*z by positivity)
    have eq:w*lam*z*(5/2*Q.Y)=(5*lam/2)*(w^3*Q.Y):=by
      calc
        _=w*lam*w^2*(5/2*Q.Y):=congrArg (fun zz:ℝ=>w*lam*zz*(5/2*Q.Y)) w2.symm
        _=_:=by ring
    rw [eq] at V
    nlinarith only [V]
  have nonneg:0 ≤ w*(((T/z)-b)^2/(2*(T/z))):=by positivity
  change (C+E)*(w*(k:ℝ)*(Q.p-Q.baseline-Q.cap)+w^2*Q.cap*((∑ j∈range k,s^(j+1))/w))+
       C*w*(k:ℝ)*(1/(T-1)-Q.p)+(5*lam/2)*(w^3*Q.Y) ≤ _
  nlinarith only [H1,R1,J2,Q1,S,nonneg]

#print axioms exact_scaled_budget
end
end HeterogeneousSure
end OrderValue
