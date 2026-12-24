import Mathlib.Tactic
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- The gap numerator after bounding the accumulated convex rank profile
using its first crossing of the average deficit. -/
theorem threshold_gap_identity (m t:ℝ)(ht:0<t):
    let N := (m+1)*(m+2)
    let Q := (5/2)*N + m*(m+1)/(2*t)-(t-1)/2
    (2/5)*Q - m*(m+1-t/2) = m^2/(5*t)+m*t/2+2*m+m/(5*t)-t/5+11/5 := by
  dsimp
  field_simp
  <;> ring

/-- Exact, rational-parameter AM-GM lower bound. If z²=m and c²≤2/5,
then the competing threshold penalties are at least c m z. -/
theorem threshold_gap_amgm (m t z c:ℝ)(hm:0≤m)(ht:0<t)(hz:z^2=m)(hc:c^2≤2/5):
    c*m*z≤m^2/(5*t)+m*t/2 := by
  have K : 0≤(1/5-c^2/2)*m := mul_nonneg (by linarith) hm
  have H : c*z*t ≤ m/5+t^2/2 := by
    nlinarith only [sq_nonneg (t-c*z), K, congrArg (fun x:ℝ=>c^2*x) hz]
  have W:=mul_le_mul_of_nonneg_left H hm
  apply (mul_le_mul_right ht).mp
  have E:(m^2/(5*t)+m*t/2)*t=m*(m/5+t^2/2):=by field_simp <;> ring
  rw [E]
  nlinarith only [W]

/-- Uniform finite bound on the deficit from the first-order constant.
The parameter a splits small and large crossing thresholds. -/
theorem threshold_second_order_bound (m t z a c:ℝ)(hm:1≤m)(ht:1≤t)(htm:t≤m)
    (hz:0≤z)(hz2:z^2=m)(ha:1≤a)(hc:0≤c)(hc2:c^2≤2/5):
    let N := (m+1)*(m+2)
    let Q := (5/2)*N + m*(m+1)/(2*t)-(t-1)/2
    min (m^2/(15*a*N)) (c*m*z/(N*(5/2+1/(2*a)))) ≤
      2/5 - m*(m+1-t/2)/Q := by
  dsimp only
  let N := (m+1)*(m+2)
  let Q := (5/2)*N + m*(m+1)/(2*t)-(t-1)/2
  have m0:0<m:=by linarith
  have t0:0<t:=by linarith
  have a0:0<a:=by linarith
  have N0:0<N:=by dsimp [N];positivity
  have Nge:m*(m+1)≤N:=by dsimp [N];nlinarith
  have Qp:0<Q:=by
    have H:0≤m*(m+1)/(2*t):=by positivity
    have J:0≤m^2:=sq_nonneg m
    dsimp [Q,N];nlinarith only [H,J,hm,htm]
  change min (m^2/(15*a*N)) (c*m*z/(N*(5/2+1/(2*a)))) ≤ 2/5-m*(m+1-t/2)/Q
  have ident:=threshold_gap_identity m t t0
  change (2/5)*Q-m*(m+1-t/2)=_ at ident
  have remain:0≤m*t/2+2*m+m/(5*t)-t/5+11/5:=by
    have I:0≤m*t/2:=by positivity
    have J:0≤m/(5*t):=by positivity
    linarith only [I,J,htm,hm]
  have remain':0≤2*m+m/(5*t)-t/5+11/5:=by
    have J:0≤m/(5*t):=by positivity
    linarith only [J,htm,hm]
  have eq:(2/5:ℝ)-m*(m+1-t/2)/Q=((2/5)*Q-m*(m+1-t/2))/Q:=by field_simp <;> ring
  rw [eq,ident]
  rcases le_or_gt t a with h|h
  · apply (min_le_left _ _).trans
    have denom:Q≤3*N:=by
      have I:m*(m+1)/(2*t)≤N/2:=by
        have J:(N/2)*(2*t)≥N:=by nlinarith only [mul_nonneg N0.le (sub_nonneg.mpr ht)]
        exact (div_le_iff₀ (by positivity)).mpr (Nge.trans J)
      dsimp [Q];linarith
    have L:m^2/(5*a)≤m^2/(5*t):=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    calc
      m^2/(15*a*N)= (m^2/(5*a))/(3*N):=by field_simp <;> ring
      _≤(m^2/(5*a))/Q:=div_le_div_of_nonneg_left (by positivity) Qp denom
      _≤_:=div_le_div_of_nonneg_right (by linarith only [L,remain]) Qp.le
  · apply (min_le_right _ _).trans
    have denom:Q≤N*(5/2+1/(2*a)):=by
      have I:m*(m+1)/(2*t)≤N/(2*a):=by
        calc
          _≤N/(2*t):=div_le_div_of_nonneg_right Nge (by positivity)
          _≤_:=div_le_div_of_nonneg_left N0.le (by positivity) (by linarith)
      have ID:N*(5/2+1/(2*a))=5/2*N+N/(2*a):=by ring
      rw [ID]
      dsimp [Q]
      linarith
    have A:=threshold_gap_amgm m t z c m0.le t0 hz2 hc2
    calc
      c*m*z/(N*(5/2+1/(2*a)))≤c*m*z/Q:=div_le_div_of_nonneg_left (by positivity) Qp denom
      _≤_:=div_le_div_of_nonneg_right (by linarith only [A,remain']) Qp.le

#print axioms threshold_gap_identity
#print axioms threshold_gap_amgm
#print axioms threshold_second_order_bound

end
end HeterogeneousSure
end OrderValue
