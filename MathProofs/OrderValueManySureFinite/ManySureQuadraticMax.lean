import MathProofs.OrderValueManySureFinite.ManySureQuadraticForm
namespace ManySure
open scoped BigOperators
open Filter Topology
noncomputable section

structure Quad where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  F : ℝ

def Quad.valid (q : Quad) := 0≤q.B ∧ q.B≤q.A ∧ 0<q.C ∧ 0≤q.D ∧ 0≤q.F
def Quad.qn (q : Quad) (y : ℝ) := q.A*y-q.B*y^2
def Quad.qd (q : Quad) (y : ℝ) := q.C+q.D*y+q.F*y^2
def Quad.val (q : Quad) (y : ℝ) := q.qn y/q.qd y
def Quad.P (q : Quad) := q.B*q.C
def Quad.K (q : Quad) := q.A*q.F+q.B*q.D
def Quad.R (q : Quad) := q.A*q.C
def Quad.arg (q : Quad) : ℝ :=
  if 2*q.P+q.K≤q.R then 1
  else q.R/(q.P+Real.sqrt (q.P^2+q.R*q.K))
def Quad.best (q : Quad) := q.val q.arg

theorem Quad.dpos (q : Quad) (H : q.valid) (y : ℝ) (hy : 0≤y) : 0<q.qd y := by
  rcases H with ⟨hb,hba,hc,hd,hf⟩
  unfold Quad.qd; positivity
theorem Quad.pkr (q : Quad) (H : q.valid) : 0≤q.P ∧ 0≤q.K ∧ 0≤q.R := by
  rcases H with ⟨hb,hba,hc,hd,hf⟩
  have ha:=hb.trans hba
  unfold Quad.P Quad.K Quad.R
  exact ⟨mul_nonneg hb hc.le,add_nonneg (mul_nonneg ha hf) (mul_nonneg hb hd),mul_nonneg ha hc.le⟩

theorem Quad.arg_properties (q : Quad) (H : q.valid) :
    0≤q.arg ∧ q.arg≤1 ∧ (q.arg=1 ∧ 2*q.P+q.K≤q.R ∨ 2*q.P*q.arg+q.K*q.arg^2=q.R) := by
  rcases q.pkr H with ⟨p0,k0,r0⟩
  unfold Quad.arg
  split_ifs with h
  · exact ⟨by norm_num,le_rfl,Or.inl ⟨rfl,h⟩⟩
  · have R0 : 0<q.R := by
      by_contra! R0
      rcases H with ⟨hb,hba,hc,hd,hf⟩
      have ha:=hb.trans hba
      have A : q.A≤0 := nonpos_of_mul_nonpos_left (show q.A*q.C≤0 from R0) hc
      have A0:=le_antisymm A ha
      have B0 : q.B=0 := le_antisymm (hba.trans A) hb
      unfold Quad.R Quad.P Quad.K at h
      rw [A0,B0] at h
      simp at h
    let s:=Real.sqrt (q.P^2+q.R*q.K)
    have s0 : 0≤s := Real.sqrt_nonneg _
    have s2 : s^2=q.P^2+q.R*q.K := Real.sq_sqrt (by positivity)
    have d0 : 0<q.P+s := by
      by_contra! hz
      have P0 : q.P=0 := by linarith
      have S0 : s=0 := by linarith
      have K0 : q.K=0 := by rw [P0,S0] at s2; simp at s2; exact s2.resolve_left R0.ne'
      rw [P0,K0] at h;linarith
    let z:=q.R/(q.P+s)
    have z0 : 0<z := div_pos R0 d0
    have eq : 2*q.P*z+q.K*z^2=q.R := by
      have ZD : z*(q.P+s)=q.R := by dsimp [z];exact div_mul_cancel₀ _ d0.ne'
      have EE : (q.P+s)^2=2*q.P*(q.P+s)+q.R*q.K := by nlinarith only [s2]
      have F : (q.P+s)^2*(2*q.P*z+q.K*z^2-q.R)=0 := by
        calc
          _ = 2*q.P*(q.P+s)*(z*(q.P+s))+q.K*(z*(q.P+s))^2-q.R*(q.P+s)^2 := by ring
          _ = _ := by rw [ZD,EE];ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_left (pow_ne_zero _ d0.ne'))
    have z1 : z≤1 := by
      by_contra! zz
      have A : q.P≤q.P*z := by nlinarith [mul_nonneg p0 (sub_nonneg.mpr zz.le)]
      have B : q.K≤q.K*z^2 := by
        have L : 1≤z^2 := by nlinarith [sq_nonneg (z-1)]
        nlinarith [mul_nonneg k0 (sub_nonneg.mpr L)]
      push_neg at h
      linarith
    exact ⟨z0.le,z1,Or.inr eq⟩

theorem Quad.cross_diff (q : Quad) (u v : ℝ) :
    q.qn v*q.qd u-q.qn u*q.qd v =
      (v-u)*(q.R-q.P*(u+v)-q.K*u*v) := by
  unfold Quad.qn Quad.qd Quad.R Quad.P Quad.K
  ring

theorem Quad.best_dominates (q : Quad) (H : q.valid) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    q.val y≤q.best := by
  rcases q.arg_properties H with ⟨z0,z1,alt⟩
  rcases q.pkr H with ⟨p0,k0,r0⟩
  unfold Quad.best Quad.val
  rw [div_le_div_iff₀ (q.dpos H y hy0) (q.dpos H q.arg z0)]
  have C:=q.cross_diff y q.arg
  have G : 0≤(q.arg-y)*(q.R-q.P*(y+q.arg)-q.K*y*q.arg) := by
    rcases alt with ⟨hz,hR⟩|hR
    · rw [hz,mul_one]
      apply mul_nonneg (sub_nonneg.mpr hy1)
      nlinarith [mul_nonneg p0 (sub_nonneg.mpr hy1),mul_nonneg k0 (sub_nonneg.mpr hy1)]
    · have E : (q.arg-y)*(q.R-q.P*(y+q.arg)-q.K*y*q.arg) =
          (q.arg-y)^2*(q.P+q.K*q.arg) := by rw [←hR];ring
      rw [E];positivity
  linarith only [C,G]

def approxArg (q : Quad) (n : ℕ) := q.arg*(1-1/((n:ℝ)+1))

theorem approxArg_bounds (q : Quad) (H : q.valid) (n : ℕ) :
    0≤approxArg q n ∧ approxArg q n<1 := by
  rcases q.arg_properties H with ⟨z0,z1,_⟩
  have h : 0<1/((n:ℝ)+1) := by positivity
  have h' : 1/((n:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).2 (by linarith [show 0≤(n:ℝ) by positivity])
  unfold approxArg
  constructor
  · exact mul_nonneg z0 (sub_nonneg.mpr h')
  · have E := mul_le_mul_of_nonneg_right z1 (sub_nonneg.mpr h')
    linarith

theorem approxArg_limit (q : Quad) : Tendsto (approxArg q) atTop (𝓝 q.arg) := by
  have J : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
    exact Eventually.of_forall (fun n=>by linarith)
  have H := tendsto_inv_atTop_zero.comp J
  unfold approxArg
  convert tendsto_const_nhds.mul (tendsto_const_nhds.sub H : Tendsto (fun n : ℕ=>1-((n:ℝ)+1)⁻¹) atTop (𝓝 (1-0))) using 1
  · ext n;ring
  · ring_nf

theorem quad_best_limit (q : Quad) (H : q.valid) : Tendsto (fun n=>q.val (approxArg q n)) atTop (𝓝 q.best) := by
  have dh : q.qd q.arg≠0 := (q.dpos H q.arg (q.arg_properties H).1).ne'
  have C : ContinuousAt (fun y=>q.val y) q.arg := by
    unfold Quad.val Quad.qn Quad.qd
    fun_prop (disch := exact dh)
  exact C.tendsto.comp (approxArg_limit q)

#print axioms Quad.best_dominates
#print axioms quad_best_limit
end
end ManySure
