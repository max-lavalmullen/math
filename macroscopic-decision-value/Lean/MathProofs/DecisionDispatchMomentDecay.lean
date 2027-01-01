import MathProofs.DecisionDispatchNoisySlice
namespace DecisionDispatch
open Finset
noncomputable section
/-- Sharp monomial majorant of a positive-part hinge, attaining equality
at the nonzero tangency point p*c/(p-1). -/
theorem sharp_hinge_power (p:ℕ) (u c:ℝ) (hp:2 ≤ p) (hu:0 ≤ u) (hc:0<c):
    max (u-c) 0 ≤ (c/((p:ℝ)-1))*(u/(c*(p:ℝ)/((p:ℝ)-1)))^p := by
  let v:ℝ:=p
  have hv:2 ≤ v:=by dsimp [v]; exact_mod_cast hp
  have vh:0<v-1:=by linarith
  let T:=c*v/(v-1)
  have ht:0<T:=by dsimp [T];positivity
  have H:=one_add_mul_sub_le_pow (show -1 ≤ u/T by exact le_trans (by norm_num) (div_nonneg hu ht.le)) p
  change 1+v*(u/T-1) ≤ (u/T)^p at H
  have M:=mul_le_mul_of_nonneg_left H (div_nonneg hc.le vh.le)
  have E:(c/(v-1))*(1+v*(u/T-1))=u-c:=by
    dsimp [T];field_simp;ring
  rw [E] at M
  apply max_le M
  exact mul_nonneg (div_nonneg hc.le vh.le) (pow_nonneg (div_nonneg hu ht.le) p)
/-- Every finite magnitude law with fixed second moment obeys a higher-moment
decay bound for noisy dispatch value. For k-wise independent facts, the
moments up to the largest even power at most k equal their IID counterparts. -/
theorem higher_moment_slice_bound {I:Type} [Fintype I] (p:ℕ) (n r d:ℝ)
    (hp:2 ≤ p) (hn:0<n) (hr:0 ≤ r) (hd:0<d) (mass:d+n*r=1)
    (μ k:I→ℝ) (mn:∀ i,0 ≤ μ i) (ms:∑ i,μ i=1)
    (kn:∀ i,0 ≤ k i) (ku:∀ i,k i ≤ n)
    (m2:∑ i,μ i*(k i)^2=n):
    (∑ i,μ i*sliceScore n r d (k i)) ≤ d+r+
      (d/((p:ℝ)-1))*(r/(d*(p:ℝ)/((p:ℝ)-1)))^p*(∑ i,μ i*(k i)^p) := by
  let v:ℝ:=p
  have hv:2 ≤ v:=by dsimp [v]; exact_mod_cast hp
  have T:0<d*v/(v-1):=div_pos (mul_pos hd (by linarith)) (by linarith)
  have cpos:0 ≤ d/(v-1):=div_nonneg hd.le (by linarith)
  let A:=d/(v-1)*(r/(d*v/(v-1)))^p
  have point(i:I):sliceScore n r d (k i) ≤ d+r*(k i)^2/n+A*(k i)^p:=by
    rw [slice_excess n r d _ hn hr hd.le (kn i) (ku i) mass]
    have U: (n-k i)*max (r*k i-d) 0/n ≤ max (r*k i-d) 0:=by
      apply (div_le_iff₀ hn).mpr
      nlinarith [mul_nonneg (kn i) (le_max_right (r*k i-d) 0)]
    have H:=sharp_hinge_power p (r*k i) d hp (mul_nonneg hr (kn i)) hd
    have E:r*k i/(d*v/(v-1))=(r/(d*v/(v-1)))*k i:=by ring
    change max (r*k i-d) 0 ≤ d/(v-1)*(r*k i/(d*v/(v-1)))^p at H
    rw [E,mul_pow] at H
    unfold A
    linarith [H,U]
  calc
    _ ≤ ∑ i,μ i*(d+r*(k i)^2/n+A*(k i)^p):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (point i) (mn i)
    _ = _ := by
      have E(i:I):μ i*(d+r*(k i)^2/n+A*(k i)^p)=μ i*d+(r/n)*(μ i*(k i)^2)+A*(μ i*(k i)^p):=by ring
      simp_rw [E,sum_add_distrib,←mul_sum,←sum_mul,ms,m2,one_mul]
      change d+r/n*n+A*(∑ i,μ i*(k i)^p)=d+r+_
      rw [div_mul_cancel₀ _ hn.ne']
#print axioms sharp_hinge_power
#print axioms higher_moment_slice_bound
end
end DecisionDispatch
