import MathProofs.OrderValueActiveSecondOrder.ThirdOrderBasicRates
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1500000

/-- Bounded third-order correction bounds the three independent scaled
nonnegative slacks and the full rank plateau. -/
theorem finite_exact_rate_bounds (m:ℕ)(z w b delta K lam V:ℝ)
    (Q:ExactThirdOrderData m z b delta K lam)(wp:0<w)(zp:0<z)(w2:w^2=z)(z2:z^2=(m:ℝ))
    (lp:1/5 ≤ lam)(Vp:0 ≤ V)
    (h:w*(delta*((5/2)*(((m:ℝ)+1)*((m:ℝ)+2))/(m:ℝ)^2+90*K/z)-b) ≤ V)
    (r:ℕ)(tr:Q.t<r)(rm:r ≤ m)
    (tail:(m:ℝ)/2 ≤ (m:ℝ)-(r:ℝ))
    (rat:(m:ℝ)-(r:ℝ) ≤ 4*((r:ℝ)-(Q.t:ℝ))):
    0 ≤ w^3*Q.Y ∧ w^3*Q.Y ≤ 2*V ∧
    0 ≤ w^2*Q.baseline ∧ w^2*Q.baseline ≤ (10*V/3)/w ∧
    0 ≤ w^2*(Q.pfull-1/(Q.t:ℝ)) ∧ w^2*(Q.pfull-1/(Q.t:ℝ)) ≤ 200*V/w ∧
    0 ≤ w^2*(Q.p-1/(Q.t:ℝ)) ∧ w^2*(Q.p-1/(Q.t:ℝ)) ≤ 200*V/w ∧
    |w^2*(Q.p-Q.pfull)| ≤ 200*V/w:=by
  have tpos:0<(Q.t:ℝ):=by exact_mod_cast (show 0<Q.t by have :=Q.tpos;omega)
  have Lpos:0<lam:=by linarith
  have A0:0 ≤ Q.A/z:=div_nonneg Q.An zp.le
  have D0:0 ≤ Q.D/z^3:=div_nonneg Q.Dn (pow_nonneg zp.le _)
  have q0:0 ≤ Q.q:=Q.qn
  have B0:0 ≤ ((Q.t:ℝ)/z-b)^2/(2*((Q.t:ℝ)/z)):=by positivity
  have I:=mul_le_mul_of_nonneg_left Q.bound wp.le
  have sq:0 ≤ w*(((Q.t:ℝ)/z-b)^2/(2*((Q.t:ℝ)/z))):=mul_nonneg wp.le B0
  have Q5:w*lam*z*Q.q ≤ V:=by
    linarith only [I,h,mul_nonneg wp.le A0,mul_nonneg (mul_nonneg wp.le Lpos.le) D0,sq]
  have D5:w*lam*(Q.D/z^3) ≤ V:=by
    linarith only [I,h,mul_nonneg wp.le A0,mul_nonneg (mul_nonneg (mul_nonneg wp.le Lpos.le) zp.le) q0,sq]
  have J:w^3*Q.q ≤ 5*V:=by
    have H:=mul_le_mul_of_nonneg_right lp (show 0 ≤ w*z*Q.q from mul_nonneg (mul_nonneg wp.le zp.le) Q.qn)
    have E:w*z*Q.q=w^3*Q.q:=by
      nlinarith only [congrArg (fun r:ℝ=>w*r*Q.q) w2]
    nlinarith only [H,Q5,E]
  have YB:w^3*Q.Y ≤ 2*V:=by
    nlinarith only [mul_le_mul_of_nonneg_left Q.Ycost (show 0 ≤ w^3 by positivity),J]
  have BB:w^2*Q.baseline ≤ (10*V/3)/w:=by
    apply (le_div_iff₀ wp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left Q.basecost (show 0 ≤ w^3 by positivity),J]
  have DB:Q.D ≤ 5*V*w^5:=by
    have H:=mul_le_mul_of_nonneg_right lp (show 0 ≤ w*(Q.D/z^3) from mul_nonneg wp.le D0)
    have J:w*(Q.D/z^3)/5 ≤ V:=by nlinarith only [D5,H]
    apply (mul_le_mul_right wp).mp
    have G:=mul_le_mul_of_nonneg_right J (show 0 ≤ 5*z^3 by positivity)
    have R:w*(Q.D/z^3)/5*(5*z^3)=w*Q.D:=by field_simp [zp.ne'] <;> ring <;> simp
    rw [R] at G
    have E:V*(5*z^3)=5*V*w^6:=by
      calc
        _=V*(5*(w^2)^3):=congrArg (fun r:ℝ=>V*(5*r^3)) w2.symm
        _=_:=by ring
    rw [E] at G
    nlinarith only [G]
  obtain ⟨pq,PQ⟩:=Q.plateau r tr rm rat tail
  have z4:w^4=(m:ℝ):=by rw [←z2,←w2];ring
  have capR:w^2*(Q.pfull-1/(Q.t:ℝ)) ≤ 200*V/w:=by
    rw [←z4] at PQ
    apply (le_div_iff₀ wp).mpr
    have R:=mul_le_mul_of_nonneg_left PQ (show 0 ≤ w^3 by positivity)
    have A:w^3*(40*Q.D/(w^4)^2)=40*Q.D/w^5:=by field_simp <;> ring
    rw [A] at R
    have B:40*Q.D/w^5 ≤ 200*V:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [DB])
    nlinarith only [R,B]
  have capN:0 ≤ w^2*(Q.pfull-1/(Q.t:ℝ)):=mul_nonneg (by positivity) (sub_nonneg.mpr (Q.pp.trans pq))
  have pN:0 ≤ w^2*(Q.p-1/(Q.t:ℝ)):=mul_nonneg (by positivity) (sub_nonneg.mpr Q.pp)
  have pR:w^2*(Q.p-1/(Q.t:ℝ)) ≤ 200*V/w:=(mul_le_mul_of_nonneg_left (sub_le_sub_right pq _) (by positivity)).trans capR
  have absR:|w^2*(Q.p-Q.pfull)| ≤ 200*V/w:=by
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr pq))]
    nlinarith only [capR,pN]
  exact ⟨mul_nonneg (pow_nonneg wp.le _) Q.Yn,YB,mul_nonneg (sq_nonneg _) Q.basen,BB,capN,capR,pN,pR,absR⟩

#print axioms finite_exact_rate_bounds
end
end HeterogeneousSure
end OrderValue
