import MathProofs.OrderValueActiveSecondOrder.ThirdOrderExactData
namespace OrderValue
namespace HeterogeneousSure
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Separate normalized hidden and revealed costs of the same population
transient. This preserves the information needed for equality rigidity. -/
theorem individual_scaled_budgets (m:ℕ)(z w b delta K lam:ℝ)
    (Q:ExactThirdOrderData m z b delta K lam)(wp:0<w)(w2:w^2=z)
    (k:ℕ)(t2:2 ≤ Q.t)(k1:1 ≤ k)(kt:k<Q.t-1)(cp:0<Q.cap):
    let s:ℝ:=1-Q.Y/Q.cap-(k:ℝ)/((m:ℝ)-(k:ℝ))
    let C:ℝ:=((Q.t:ℝ)-(k:ℝ))/(2*w^2)
    let E:ℝ:=((m:ℝ)-(Q.t:ℝ))*((m:ℝ)-(Q.t:ℝ)+1)/(2*w^6*(Q.t:ℝ))
    let U:ℝ:=w*(k:ℝ)*(Q.p-Q.baseline-Q.cap)+w^2*Q.cap*((∑ j∈range k,s^(j+1))/w)
    0 ≤ s →
    C*(U+w*(k:ℝ)*(1/((Q.t:ℝ)-1)-Q.p)) ≤ Q.A/w ∧
    E*U ≤ Q.D/w^5:=by
  dsimp only
  intro s0
  let T:ℝ:=Q.t
  let C:ℝ:=(T-(k:ℝ))/(2*w^2)
  let E:ℝ:=((m:ℝ)-T)*((m:ℝ)-T+1)/(2*w^6*T)
  let s:ℝ:=1-Q.Y/Q.cap-(k:ℝ)/((m:ℝ)-(k:ℝ))
  let U:ℝ:=w*(k:ℝ)*(Q.p-Q.baseline-Q.cap)+w^2*Q.cap*((∑ j∈range k,s^(j+1))/w)
  have Tp:0<T:=by dsimp [T];exact_mod_cast (show 0<Q.t by omega)
  have ktR:(k:ℝ) ≤ T:=by dsimp [T];exact_mod_cast (show k≤Q.t by omega)
  have tmR:T ≤ (m:ℝ):=by dsimp [T];exact_mod_cast Q.tmax
  have Cn:0 ≤ C:=div_nonneg (sub_nonneg.mpr ktR) (by positivity)
  have En:0 ≤ E:=by
    dsimp [E]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr tmR) (by linarith)) (by positivity)
  obtain ⟨P,Pn,J,H,R⟩:=Q.transient k t2 k1 kt cp s0
  have Ju:U≤w*P:=by
    dsimp [U]
    have V:=mul_le_mul_of_nonneg_left J wp.le
    have I:w^2*Q.cap*((∑ j∈range k,s^(j+1))/w)=w*Q.cap*(∑ j∈range k,s^(j+1)):=by field_simp <;> ring
    rw [I]
    nlinarith only [V]
  have H1:C*(w*P+w*(k:ℝ)*(1/(T-1)-Q.p))≤Q.A/w:=by
    have V:=div_le_div_of_nonneg_right H wp.le
    have I:((T-(k:ℝ))/2)*(P+(k:ℝ)*(1/(T-1)-Q.p))/w=C*(w*P+w*(k:ℝ)*(1/(T-1)-Q.p)):=by dsimp [C];field_simp [wp.ne'] <;> ring
    rw [I] at V
    exact V
  have R1:E*(w*P)≤Q.D/w^5:=by
    have V:=div_le_div_of_nonneg_right R (pow_nonneg wp.le 5)
    have I:((m:ℝ)-T)*((m:ℝ)-T+1)/2*P/T/w^5=E*(w*P):=by dsimp [E];field_simp [wp.ne',Tp.ne'] <;> ring
    rw [I] at V;exact V
  exact ⟨(mul_le_mul_of_nonneg_left (add_le_add_right Ju _) Cn).trans H1,(mul_le_mul_of_nonneg_left Ju En).trans R1⟩

#print axioms individual_scaled_budgets
end
end HeterogeneousSure
end OrderValue
