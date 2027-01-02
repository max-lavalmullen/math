import MathProofs.DecisionDispatchNoisySlice
namespace DecisionDispatch
open Finset
noncomputable section
/-- In the positive-threshold band, completing a square gives a sharp upper
bound on the excess per unit second moment. -/
theorem tail_quadratic_identity (n r d k : ℝ) (hn:0<n) (hd:0<d)
    (mass:d+n*r=1) :
  (1/(4*n^2*d)-r/n)*k^2 - (n-k)*(r*k-d)/n =
    (k-2*n*d)^2/(4*n^2*d) := by
  have hN : n ≠ 0 := hn.ne'
  have hD : d ≠ 0 := hd.ne'
  have A : r+d/n=1/n := by
    field_simp
    linarith
  calc
    _ = k^2/(4*n^2*d)-(r+d/n)*k+d := by field_simp <;> ring
    _ = _ := by rw [A];field_simp <;> ring
theorem tail_excess_bound (n r d k:ℝ) (hn:0<n) (hr:0≤r) (hd:0<d)
    (mass:d+n*r=1) (hk:0≤k) (hkn:k≤n) :
    (n-k)*max (r*k-d) 0/n ≤ (1/(4*n^2*d)-r/n)*k^2 := by
  have M:0≤1/(4*n^2*d)-r/n := by
    have A:0<4*n^2*d:=by positivity
    apply sub_nonneg.mpr
    apply (le_div_iff₀ A).2
    have E : (r/n)*(4*n^2*d)=4*n*r*d:=by field_simp <;> ring
    rw [E]
    nlinarith [sq_nonneg (2*d-1),congrArg (fun z:ℝ=>z*d) mass]
  by_cases h:0≤r*k-d
  · rw [max_eq_left h]
    have E:=tail_quadratic_identity n r d k hn hd mass
    have P:0≤(k-2*n*d)^2/(4*n^2*d):=by positivity
    linarith
  · rw [max_eq_right (le_of_not_ge h),mul_zero,zero_div]
    exact mul_nonneg M (sq_nonneg k)
theorem tail_law_bound {Ω:Type} [Fintype Ω] (p k:Ω→ℝ) (n r d:ℝ)
    (hn:0<n) (hr:0≤r) (hd:0<d) (mass:d+n*r=1)
    (pn:∀ x,0≤p x) (ps:∑ x,p x=1) (moment:∑ x,p x*(k x)^2=n)
    (hk:∀ x,0≤k x) (hkn:∀ x,k x≤n) :
    (∑ x,p x*sliceScore n r d (k x))≤d+1/(4*n*d) := by
  have H (x:Ω) : sliceScore n r d (k x) ≤ d+(1/(4*n^2*d))*(k x)^2 := by
    rw [slice_excess n r d _ hn hr hd.le (hk x) (hkn x) mass]
    have E:=tail_excess_bound n r d (k x) hn hr hd mass (hk x) (hkn x)
    have I : d+r*(k x)^2/n+(1/(4*n^2*d)-r/n)*(k x)^2=d+1/(4*n^2*d)*(k x)^2:=by ring
    linarith
  calc
    _ ≤ ∑ x,p x*(d+1/(4*n^2*d)*(k x)^2) :=sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (H x) (pn x)
    _ =d+1/(4*n*d) := by
      simp_rw [mul_add,←mul_left_comm (1/(4*n^2*d))]
      rw [sum_add_distrib,←sum_mul,ps,one_mul,←mul_sum,moment]
      field_simp <;> ring
theorem tail_point_equality (n r d:ℝ) (hn:0<n) (hr:0≤r) (hd:0<d)
    (mass:d+n*r=1) (hl:2*n*d≤n) :
    sliceScore n r d (2*n*d)=d+1/(4*n^2*d)*(2*n*d)^2 := by
  have kpos:0≤2*n*d:=by positivity
  have h:0≤r*(2*n*d)-d:=by
    have A:2*d≤1 := by
      by_contra! z
      have z' := mul_pos hn (sub_pos.mpr z)
      nlinarith
    have B:0≤d*(1-2*d):=mul_nonneg hd.le (by linarith)
    nlinarith [congrArg (fun z:ℝ=>z*d) mass]
  rw [slice_excess n r d _ hn hr hd.le kpos hl mass,max_eq_left h]
  have E:=tail_quadratic_identity n r d (2*n*d) hn hd mass
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_div] at E
  have R : d+r*(2*n*d)^2/n+(1/(4*n^2*d)-r/n)*(2*n*d)^2 = d+1/(4*n^2*d)*(2*n*d)^2 := by ring
  linarith [E,R]
#print axioms tail_quadratic_identity
#print axioms tail_excess_bound
#print axioms tail_law_bound
#print axioms tail_point_equality
end
end DecisionDispatch
