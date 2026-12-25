import MathProofs.OrderValueActiveSecondOrder.FourthOrderExponentialRank
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform in time, not merely pointwise, sensitivity of a decaying
exponential to its positive rate. -/
theorem exp_decay_uniform_ordered (a b t:ℝ)(ap:0<a)(ab:a≤b)(t0:0≤t):
    |Real.exp (-a*t)-Real.exp (-b*t)|≤(b-a)/a:=by
  have E: -b*t≤ -a*t:=by nlinarith only [mul_le_mul_of_nonneg_right ab t0]
  have M:=Real.exp_le_exp.mpr E
  have L:1-Real.exp (-(b-a)*t)≤(b-a)*t:=by
    linarith only [Real.add_one_le_exp (-(b-a)*t)]
  have F:Real.exp (-b*t)=Real.exp (-a*t)*Real.exp (-(b-a)*t):=by
    rw [←Real.exp_add];congr 1;ring
  have Z: a*t≤Real.exp (a*t):=by linarith only [Real.add_one_le_exp (a*t)]
  have I:t*Real.exp (-a*t)≤1/a:=by
    apply (le_div_iff₀ ap).mpr
    have H:=mul_le_mul_of_nonneg_right Z (Real.exp_nonneg (-a*t))
    have J:Real.exp (a*t)*Real.exp (-a*t)=1:=by rw [←Real.exp_add];simp
    rw [J] at H
    nlinarith only [H]
  rw [abs_of_nonneg (sub_nonneg.mpr M),F]
  -- Use exp(-a t)(1-exp(-(b-a)t)).
  calc
    _≤Real.exp (-a*t)*((b-a)*t):=by
      nlinarith only [mul_le_mul_of_nonneg_left L (Real.exp_nonneg (-a*t))]
    _=(b-a)*(t*Real.exp (-a*t)):=by ring
    _≤(b-a)*(1/a):=mul_le_mul_of_nonneg_left I (sub_nonneg.mpr ab)
    _=_:=by ring

theorem exp_decay_uniform (a b c t:ℝ)(cp:0<c)(ca:c≤a)(cb:c≤b)(t0:0≤t):
    |Real.exp (-a*t)-Real.exp (-b*t)|≤|a-b|/c:=by
  rcases le_total a b with H|H
  · have ap:0<a:=cp.trans_le ca
    have L:=exp_decay_uniform_ordered a b t ap H t0
    rw [abs_of_nonpos (sub_nonpos.mpr H),neg_sub]
    apply L.trans
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr H) cp ca
  · have bp:0<b:=cp.trans_le cb
    have L:=exp_decay_uniform_ordered b a t bp H t0
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr H)]
    apply L.trans
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr H) cp cb

theorem uniform_geometric_exp_limit (u ρ:ℕ→ℝ)(α:ℝ)(ap:0<α)
    (U:Tendsto u atTop (𝓝 0))(R:Tendsto (fun n=>ρ n/u n) atTop (𝓝 α))
    (up:∀ᶠ n in atTop,0<u n)(bounds:∀ᶠ n in atTop,0≤ρ n ∧ ρ n<1):
    ∀ ε:ℝ,0<ε → ∀ᶠ n in atTop,∀ j:ℕ,
      |(1-ρ n)^j-Real.exp (-α*((j:ℝ)*u n))|<ε:=by
  have R0:Tendsto ρ atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>ρ n/u n*u n) atTop (𝓝 0) by simpa using R.mul U).congr'
    filter_upwards [up] with n H
    field_simp [H.ne']
  let a n:= -Real.log (1-ρ n)/u n
  have A:Tendsto a atTop (𝓝 α):=by
    have hi:Tendsto (fun n=>(ρ n/u n)/(1-ρ n)) atTop (𝓝 α):=by
      simpa using R.div ((tendsto_const_nhds (x:=(1:ℝ))).sub R0) (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' R hi
    · filter_upwards [up,bounds] with n un H
      have L:=Real.log_le_sub_one_of_pos (show 0<1-ρ n by linarith)
      unfold a
      exact div_le_div_of_nonneg_right (by linarith only [L]) un.le
    · filter_upwards [up,bounds] with n un H
      have p:0<1-ρ n:=by linarith
      have I:=Real.one_sub_inv_le_log_of_pos p
      have E:1-(1-ρ n)⁻¹= -ρ n/(1-ρ n):=by field_simp [p.ne'] <;> ring
      rw [E] at I
      unfold a
      have I0:-(ρ n/(1-ρ n))≤Real.log (1-ρ n):=by simpa only [neg_div] using I
      have Q:=div_le_div_of_nonneg_right (show -Real.log (1-ρ n)≤ρ n/(1-ρ n) by linarith only [I0]) un.le
      convert Q using 1 <;> ring
  have D:Tendsto (fun n=>|a n-α|/(α/2)) atTop (𝓝 0):=by
    simpa [ap.ne'] using ((A.sub (tendsto_const_nhds (x:=α))).abs).div_const (α/2)
  intro ε ep
  filter_upwards [up,bounds,A.eventually_const_lt (show α/2<α by linarith),D.eventually_lt_const ep] with n un H an dn
  intro j
  have p:0<1-ρ n:=by linarith
  have t0:0≤(j:ℝ)*u n:=by positivity
  have E:(1-ρ n)^j=Real.exp (-a n*((j:ℝ)*u n)):=by
    unfold a
    have X:-(-Real.log (1-ρ n)/u n)*((j:ℝ)*u n)=(j:ℝ)*Real.log (1-ρ n):=by field_simp [un.ne'];ring
    rw [X,Real.exp_nat_mul,Real.exp_log p]
  rw [E]
  exact (exp_decay_uniform (a n) α (α/2) ((j:ℝ)*u n) (by positivity) an.le (by linarith) t0).trans_lt dn

#print axioms exp_decay_uniform_ordered
#print axioms exp_decay_uniform
#print axioms uniform_geometric_exp_limit
end
end HeterogeneousSure
end OrderValue
