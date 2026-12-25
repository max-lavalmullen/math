import MathProofs.OrderValueActiveSecondOrder.Threshold
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- The second-order cost decomposes into the exact optimum and a
nonnegative squared displacement of the normalized crossing. -/
theorem crossing_square_identity (v b:ℝ)(hv:0<v)(hb:b^2=2/5):
    1/(5*v)+v/2=b+(v-b)^2/(2*v):=by
  calc
    _=(2/5+v^2)/(2*v):=by field_simp;ring
    _=(b^2+v^2)/(2*v):=by rw [hb]
    _=_:=by field_simp;ring

/-- A sharp penalty for a misplaced rank crossing, exposing the term
lost when the second-order proof uses AM--GM. -/
theorem crossing_penalty (m t z b δ:ℝ)(hm:1≤m)(ht:1≤t)(htm:t≤m)
    (hz:0<z)(hz2:z^2=m)(hb:b^2=2/5)
    (hδ: z*(2/5-m*(m+1-t/2)/((5/2)*((m+1)*(m+2))+m*(m+1)/(2*t)-(t-1)/2))≤δ):
    let N := (m+1)*(m+2)
    let Q := (5/2)*N+m*(m+1)/(2*t)-(t-1)/2
    b+(t/z-b)^2/(2*(t/z))≤δ*(Q/m^2):=by
  dsimp only
  let N := (m+1)*(m+2)
  let Q := (5/2)*N+m*(m+1)/(2*t)-(t-1)/2
  have t0:0<t:=by linarith
  have m0:0<m:=by linarith
  have Qp:0<Q:=by
    have H:0≤m*(m+1)/(2*t):=by positivity
    dsimp [Q,N];nlinarith only [H,sq_nonneg m,hm,htm]
  change z*(2/5-m*(m+1-t/2)/Q)≤δ at hδ
  have I:=threshold_gap_identity m t t0
  change (2/5)*Q-m*(m+1-t/2)=_ at I
  have E:z*(2/5-m*(m+1-t/2)/Q)*Q=z*((2/5)*Q-m*(m+1-t/2)):=by field_simp;ring
  have D:=mul_le_mul_of_nonneg_right hδ Qp.le
  rw [E,I] at D
  have rem:0≤2*m+m/(5*t)-t/5+11/5:=by
    have H:0≤m/(5*t):=by positivity
    linarith
  have remz:=mul_nonneg hz.le rem
  have L:z*(m^2/(5*t)+m*t/2)≤δ*Q:=by nlinarith only [D,remz]
  have W:(1/(5*(t/z))+t/z/2)*m^2=z*(m^2/(5*t)+m*t/2):=by
    rw [←hz2]
    field_simp
    ring
  rw [←crossing_square_identity (t/z) b (by positivity) hb]
  change 1/(5*(t/z))+t/z/2≤δ*(Q/m^2)
  apply (mul_le_mul_right (show 0<m^2 by positivity)).mp
  rw [W]
  convert L using 1
  field_simp

/-- Coarse but uniform finite localization, and a quantitative squared
crossing displacement estimate. The right side vanishes for a sequence
achieving the sharp second-order constant with bounded scaled cost. -/
theorem crossing_quantitative_rigidity (m t z b δ K:ℝ)(hm:1≤m)(ht:1≤t)(htm:t≤m)
    (hz:0<z)(hz2:z^2=m)(hb:b^2=2/5)(hK:0<K)(hδK:δ≤K)
    (hδ: z*(2/5-m*(m+1-t/2)/((5/2)*((m+1)*(m+2))+m*(m+1)/(2*t)-(t-1)/2))≤δ):
    0<δ ∧ 1/(90*K)≤t/z ∧ t/z≤36*K ∧
      (t/z-b)^2≤72*K*(δ*((5/2)*((m+1)*(m+2))/m^2+90*K/z)-b):=by
  let N := (m+1)*(m+2)
  let Q := (5/2)*N+m*(m+1)/(2*t)-(t-1)/2
  let v:=t/z
  have m0:0<m:=by linarith
  have t0:0<t:=by linarith
  have vp:0<v:=by dsimp [v];positivity
  have N0:0<N:=by dsimp [N];positivity
  have Qp:0<Q:=by
    have H:0≤m*(m+1)/(2*t):=by positivity
    dsimp [Q,N];nlinarith only [H,sq_nonneg m,hm,htm]
  have J:=crossing_penalty m t z b δ hm ht htm hz hz2 hb hδ
  change b+(v-b)^2/(2*v)≤δ*(Q/m^2) at J
  have I:=crossing_square_identity v b vp hb
  rw [←I] at J
  have pos:0<1/(5*v)+v/2:=by positivity
  have δp:0<δ:=by
    by_contra! h
    have L:δ*(Q/m^2)≤0:=mul_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith only [pos,J,L]
  have Qle:Q≤3*N:=by
    have M:m*(m+1)≤N:=by dsimp [N];nlinarith
    have I:m*(m+1)/(2*t)≤N/2:=by
      apply (div_le_iff₀ (by positivity : 0<2*t)).mpr
      nlinarith only [M,mul_nonneg N0.le (sub_nonneg.mpr ht)]
    dsimp [Q];linarith
  have Nle:N≤6*m^2:=by
    dsimp [N]
    nlinarith only [hm,mul_nonneg (sub_nonneg.mpr hm) (show 0≤5*m+2 by positivity)]
  have Qrat:Q/m^2≤18:=by
    apply (div_le_iff₀ (by positivity : 0<m^2)).mpr
    linarith only [Qle,Nle]
  have bound:1/(5*v)+v/2≤18*K:=by
    calc
      _≤δ*(Q/m^2):=J
      _≤δ*18:=mul_le_mul_of_nonneg_left Qrat δp.le
      _≤_:=by linarith
  have vhi:v≤36*K:=by
    have A:0≤1/(5*v):=by positivity
    linarith only [A,bound]
  have vlo:1/(90*K)≤v:=by
    have A:0≤v/2:=by positivity
    have B:1/(5*v)≤18*K:=by linarith only [A,bound]
    have C:1≤18*K*(5*v):=(div_le_iff₀ (by positivity : 0<5*v)).mp B
    apply (div_le_iff₀ (by positivity : 0<90*K)).mpr
    nlinarith only [C]
  have tl:z/(90*K)≤t:=by
    have H:=mul_le_mul_of_nonneg_right vlo hz.le
    dsimp [v] at H
    have E:t/z*z=t:=by field_simp
    rw [E] at H
    convert H using 1
    ring
  have it:1/t≤90*K/z:=by
    apply (div_le_div_iff₀ t0 hz).mpr
    have H: z≤t*(90*K):=(div_le_iff₀ (by positivity : 0<90*K)).mp tl
    nlinarith only [H]
  have Qbetter:Q/m^2≤(5/2)*N/m^2+90*K/z:=by
    have A:m*(m+1)/(2*t)/m^2≤1/t:=by
      have E:m*(m+1)/(2*t)/m^2=(m+1)/(2*m)*(1/t):=by field_simp;ring
      rw [E]
      have B:(m+1)/(2*m)≤1:=(div_le_iff₀ (by positivity)).mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_right B (show 0≤1/t by positivity)
    have C:0≤(t-1)/2/m^2:=div_nonneg (div_nonneg (sub_nonneg.mpr ht) (by norm_num)) (by positivity)
    have E:Q/m^2=(5/2)*N/m^2+m*(m+1)/(2*t)/m^2-(t-1)/2/m^2:=by dsimp [Q];ring
    rw [E]
    linarith only [A,C,it]
  have SQ:b+(v-b)^2/(2*v)≤δ*((5/2)*N/m^2+90*K/z):=by
    rw [←I]
    exact J.trans (mul_le_mul_of_nonneg_left Qbetter δp.le)
  have A:0≤δ*((5/2)*N/m^2+90*K/z)-b:=by
    have H:0≤(v-b)^2/(2*v):=by positivity
    linarith only [SQ,H]
  have B:(v-b)^2/(2*v)≤δ*((5/2)*N/m^2+90*K/z)-b:=by linarith only [SQ]
  have C: (v-b)^2≤(δ*((5/2)*N/m^2+90*K/z)-b)*(2*v):=(div_le_iff₀ (by positivity)).mp B
  refine ⟨δp,vlo,vhi,C.trans ?_⟩
  have H:=mul_le_mul_of_nonneg_left (show 2*v≤72*K by linarith only [vhi]) A
  dsimp [N] at H
  convert H using 1 <;> ring

#print axioms crossing_square_identity
#print axioms crossing_penalty
#print axioms crossing_quantitative_rigidity
end
end HeterogeneousSure
end OrderValue
