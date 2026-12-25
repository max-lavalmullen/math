import MathProofs.OrderValueActiveSecondOrder.CrossingRigidity
namespace OrderValue
namespace HeterogeneousSure
noncomputable section

/-- The nonnegative slack in the numerator and denominator of the rank
certificate consumes the same second-order budget as rank displacement. -/
theorem crossing_weighted_slack_budget (m t z b δ K A W lam:ℝ)(hm:1≤m)(ht:1≤t)(htm:t≤m)
    (hz:0<z)(hz2:z^2=m)(hb:b^2=2/5)(hK:0<K)(hδK:δ≤K)(large:K<z/5)
    (An:0≤A)(Wn:0≤W)(lamn:0≤lam)(lamL:lam≤2/5-K/z)
    (h:(2/5-δ/z)*((5/2)*((m+1)*(m+2))+m*(m+1)/(2*t)-(t-1)/2+W)≤m*(m+1-t/2-A)):
    let N:ℝ:=(m+1)*(m+2)
    let S:ℝ:=δ*((5/2)*N/m^2+90*K/z)-b
    0<δ ∧ 0≤S ∧ A/z+lam*(W/z^3)+(t/z-b)^2/(2*(t/z))≤S:=by
  dsimp only
  let N:ℝ:=(m+1)*(m+2)
  let Q:ℝ:=(5/2)*N+m*(m+1)/(2*t)-(t-1)/2
  let T:ℝ:=m+1-t/2
  let L:ℝ:=2/5-δ/z
  have mp:0<m:=by linarith
  have tp:0<t:=by linarith
  have Qp:0<Q:=by
    have H:0≤m*(m+1)/(2*t):=by positivity
    dsimp [Q,N];nlinarith only [H,sq_nonneg m,hm,htm]
  have Lp:1/5<L:=by
    have E:δ/z<1/5:=(div_lt_iff₀ hz).mpr (by linarith only [hδK,large])
    dsimp [L];linarith
  change L*(Q+W)≤m*(T-A) at h
  have Wpos:0≤L*W:=mul_nonneg (by linarith) Wn
  have Apos:0≤m*A:=mul_nonneg mp.le An
  have H:L≤m*T/Q:=by
    apply (le_div_iff₀ Qp).mpr
    nlinarith only [h,Wpos,Apos]
  have Hδ:z*(2/5-m*T/Q)≤δ:=by
    have I:=mul_le_mul_of_nonneg_left (sub_le_sub_left H (2/5)) hz.le
    have E:z*(2/5-L)=δ:=by dsimp [L];field_simp <;> ring
    rw [E] at I
    exact I
  have rig:=crossing_quantitative_rigidity m t z b δ K hm ht htm hz hz2 hb hK hδK Hδ
  obtain ⟨δp,vlo,_,_⟩:=rig
  have tl:z/(90*K)≤t:=by
    have I:=mul_le_mul_of_nonneg_right vlo hz.le
    have E:t/z*z=t:=by field_simp
    rw [E] at I
    convert I using 1
    ring
  have it:1/t≤90*K/z:=by
    apply (div_le_div_iff₀ tp hz).mpr
    have I:z≤t*(90*K):=(div_le_iff₀ (by positivity)).mp tl
    nlinarith only [I]
  have Qbetter:Q/m^2≤(5/2)*N/m^2+90*K/z:=by
    have A:m*(m+1)/(2*t)/m^2≤1/t:=by
      have E:m*(m+1)/(2*t)/m^2=(m+1)/(2*m)*(1/t):=by field_simp <;> ring
      rw [E]
      have B:(m+1)/(2*m)≤1:=(div_le_iff₀ (by positivity)).mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_right B (show 0≤1/t by positivity)
    have C:0≤(t-1)/2/m^2:=div_nonneg (div_nonneg (sub_nonneg.mpr ht) (by norm_num)) (by positivity)
    have E:Q/m^2=(5/2)*N/m^2+m*(m+1)/(2*t)/m^2-(t-1)/2/m^2:=by dsimp [Q];ring
    rw [E];linarith only [A,C,it]
  have I:=threshold_gap_identity m t tp
  change (2/5)*Q-m*T=_ at I
  have rem:0≤2*m+m/(5*t)-t/5+11/5:=by
    have J:0≤m/(5*t):=by positivity
    linarith
  have lamLe:lam≤L:=by
    dsimp [L]
    have I:=div_le_div_of_nonneg_right hδK hz.le
    linarith only [lamL,I]
  have J:m*A+lam*W+(m^2/(5*t)+m*t/2)≤δ/z*Q:=by
    have Wle:=mul_le_mul_of_nonneg_right lamLe Wn
    dsimp [L] at h Wle
    nlinarith only [h,Wle,I,rem]
  have V:=mul_le_mul_of_nonneg_right J (show 0≤z/m^2 by positivity)
  have E1:(m*A+lam*W+(m^2/(5*t)+m*t/2))*(z/m^2)=A/z+lam*(W/z^3)+(1/(5*(t/z))+t/z/2):=by
    rw [←hz2];field_simp <;> ring
  have E2:δ/z*Q*(z/m^2)=δ*(Q/m^2):=by field_simp <;> ring
  rw [E1,E2,crossing_square_identity (t/z) b (by positivity) hb] at V
  have B:=V.trans (mul_le_mul_of_nonneg_left Qbetter δp.le)
  have p1:0≤A/z:=by positivity
  have p2:0≤lam*(W/z^3):=by positivity
  have p3:0≤(t/z-b)^2/(2*(t/z)):=by positivity
  exact ⟨δp,by linarith only [B,p1,p2,p3],by linarith only [B]⟩

#print axioms crossing_weighted_slack_budget
end
end HeterogeneousSure
end OrderValue
