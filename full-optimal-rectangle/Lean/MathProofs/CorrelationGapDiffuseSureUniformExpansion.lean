import MathProofs.CorrelationGapDiffuseSureFiniteExpansion
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0

/-- Uniform second-order remainder for a quotient with bounded first-order
coefficients and remainders. This does not require differentiability of the
remainder, so fractional parts may vary discontinuously with the parameters. -/
theorem quotient_uniform_second_order
    (a b p q e f t M m:ℝ)
    (T:0≤t)(T1:t≤1)(M0:0≤M)(m0:0 < m)(P:m≤p)
    (Q:m≤p+t*q+f)
    (A:|a/p|≤M)(C:|(b-a/p*q)/p|≤M)(B:|q|≤M)
    (E:|e|≤M*t^2)(F:|f|≤M*t^2):
    |(a+t*b+e)/(p+t*q+f)-a/p-t*((b-a/p*q)/p)|≤
      (M+3*M^2)*t^2/m:=by
  let c:ℝ:=(b-a/p*q)/p
  let z:ℝ:=p+t*q+f
  have PP:0 < p:=lt_of_lt_of_le m0 P
  have ZZ:0 < z:=lt_of_lt_of_le m0 Q
  have TC: t^2≤t:=by nlinarith only [mul_nonneg T (sub_nonneg.mpr T1)]
  have Ht:|t|=t:=abs_of_nonneg T
  have Hc:|c|≤M:=C
  have H1:|f*(a/p)|≤M^2*t^2:=by
    rw [abs_mul]
    calc
      |f| * |a/p|≤(M*t^2)*M:=mul_le_mul F A (abs_nonneg _) (by positivity)
      _=M^2*t^2:=by ring
  have H2:|t*q+f|≤2*M*t:=by
    calc
      |t*q+f|≤|t*q| + |f|:=abs_add_le _ _
      _≤t*M+M*t^2:=by rw [abs_mul,Ht];gcongr
      _≤2*M*t:=by nlinarith only [mul_le_mul_of_nonneg_left TC M0]
  have H3:|t*c*(t*q+f)|≤2*M^2*t^2:=by
    rw [abs_mul,abs_mul,Ht]
    calc
      t*|c| * |t*q+f|≤t*M*(2*M*t):=by gcongr
      _=2*M^2*t^2:=by ring
  have ID:(a+t*b+e)/z-a/p-t*c=(e-f*(a/p)-t*c*(t*q+f))/z:=by
    dsimp [z,c]
    field_simp [ne_of_gt PP,ne_of_gt ZZ]
    <;> ring
  change |(a+t*b+e)/z-a/p-t*c|≤_
  rw [ID,abs_div,abs_of_pos ZZ]
  apply (div_le_div_iff₀ ZZ m0).2
  have H4:|e-f*(a/p)-t*c*(t*q+f)|≤(M+3*M^2)*t^2:=by
    calc
      |e-f*(a/p)-t*c*(t*q+f)|≤|e-f*(a/p)| + |t*c*(t*q+f)|:=abs_sub _ _
      _≤(|e| + |f*(a/p)|)+|t*c*(t*q+f)|:=add_le_add_right (abs_sub _ _) _
      _≤(M+3*M^2)*t^2:=by linarith only [E,H1,H3]
  have H5:0≤(M+3*M^2)*t^2:=by positivity
  calc
    |e-f*(a/p)-t*c*(t*q+f)| * m≤((M+3*M^2)*t^2)*m:=mul_le_mul_of_nonneg_right H4 m0.le
    _≤((M+3*M^2)*t^2)*z:=mul_le_mul_of_nonneg_left Q H5

#print axioms quotient_uniform_second_order
end
end MathProofs.DiffuseTwoSure
