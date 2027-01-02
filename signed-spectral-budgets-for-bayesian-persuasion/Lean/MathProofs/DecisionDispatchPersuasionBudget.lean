import MathProofs.DecisionDispatchPersuasionHinge
namespace DecisionDispatch
open Finset
noncomputable section
variable {I J:Type} [Fintype I] [Fintype J]
/-- A finite posterior experiment pays a single common convex cost budget,
including selected signal masses and arbitrary leftover signals. -/
theorem persuasion_joint_convex_budget (u t:I→ℝ) (w:J→I→ℝ) (q:J→ℝ) (f:ℝ→ℝ)
    (wn:∀ j i,0≤w j i) (un:∀ i,0≤u i) (row:∀ i, (∑ j,w j i)≤u i)
    (mean:∀ j, q j*(∑ i,w j i)=∑ i,w j i*t i)
    (cv:ConvexOn ℝ Set.univ f) (nonneg:∀ x,0≤f x):
    (∑ j,(∑ i,w j i)*f (q j))≤∑ i,u i*f (t i):=by
  have each:∀ j,(∑ i,w j i)*f (q j)≤∑ i,w j i*f (t i):=by
    intro j
    let M:=∑ i,w j i
    have M0:0≤M:=sum_nonneg fun i _=>wn j i
    by_cases hM:M=0
    · have E:∀ i,w j i=0:=by
        intro i
        have L:w j i≤M:=single_le_sum (fun k _=>wn j k) (mem_univ i)
        linarith [wn j i]
      simp [E]
    have MP:0<M:=lt_of_le_of_ne M0 (Ne.symm hM)
    let v(i:I):ℝ:=w j i/M
    have V:∑ i,v i=1:=by unfold v;rw [←sum_div];exact div_self hM
    have Q:(∑ i,v i*t i)=q j:=by
      calc
        _=(∑ i,w j i*t i)/M:=by rw [sum_div];apply sum_congr rfl;intro i _;unfold v;ring
        _=q j:= (div_eq_iff hM).mpr (mean j).symm
    have H:f (q j)≤∑ i,v i*f (t i):=by
      rw [←Q]
      simpa [smul_eq_mul] using cv.map_sum_le (t:=univ) (w:=v) (p:=t)
        (fun i _=>div_nonneg (wn j i) M0) V (fun _ _=>Set.mem_univ _)
    have K:=mul_le_mul_of_nonneg_left H M0
    have R:M*(∑ i,v i*f (t i))=∑ i,w j i*f (t i):=by
      rw [mul_sum];apply sum_congr rfl;intro i _;unfold v;field_simp [hM]
    rw [R] at K
    simpa [M] using K
  calc
    _≤∑ j,∑ i,w j i*f (t i):=sum_le_sum fun j _=>each j
    _=∑ i,(∑ j,w j i)*f (t i):=by rw [sum_comm];simp_rw [sum_mul]
    _≤_:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (row i) (nonneg _)
/-- One-sided odd spectral test: positive selected atoms alone can spend no
more than the global balanced budget when charged 1+t/p. -/
theorem persuasion_odd_positive_budget (z t:I→ℝ) (p B c:ℝ)
    (hp:0<p) (hc:0≤c) (zn:∀ i,0≤z i) (tl:∀ i,-p≤t i)
    (zb:∑ i,z i≤B) (bal:∑ i,z i*t i=0)
    (g:ℝ→ℝ) (gz:∀ x,x≤c →  g x=0)
    (gu:∀ x,c<x →  g x≤1+x/p):
    ∑ i,z i*g (t i)≤B:=by
  have A:∀ i,0≤1+t i/p:=by intro i;have H: -1≤t i/p:= (le_div_iff₀ hp).2 (by linarith [tl i]);linarith
  have L:∀ i,g (t i)≤1+t i/p:=by
    intro i
    by_cases h:t i≤c
    · rw [gz _ h];exact A i
    · exact gu _ (lt_of_not_ge h)
  calc
    _≤∑ i,z i*(1+t i/p):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (L i) (zn i)
    _=(∑ i,z i)+(∑ i,z i*t i)/p:=by rw [sum_div,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
    _≤B:=by rw [bal,zero_div,add_zero];exact zb
/-- The localized odd charge dominates the Jensen lower bound for an obedient
positive action. No upper bound on the posterior mean is needed. -/
theorem persuasion_odd_hinge (w t:I→ℝ) (wn:∀ i,0≤w i) (p c a:ℝ)
    (hp:0<p) (hc:0≤c) (ca:c<a)
    (h:a*(∑ i,w i)≤∑ i,w i*t i) (m:ℕ):
    (∑ i,w i)*(a-c)^m*(1+a/p)≤
      ∑ i,w i*(max 0 (t i-c))^m*(1+max c (t i)/p):=by
  have H:=persuasion_hinge_moment w t wn c a ca h m
  have K:=persuasion_hinge_moment w t wn c a ca h (m+1)
  have P:0≤1+c/p:=by positivity
  have A:=mul_le_mul_of_nonneg_right H P
  have D:=div_le_div_of_nonneg_right K hp.le
  have E:(∑ i,w i)*(a-c)^m*(1+a/p)=
      (∑ i,w i)*(a-c)^m*(1+c/p)+(∑ i,w i)*(a-c)^(m+1)/p:=by rw [pow_succ];ring
  rw [E]
  refine (add_le_add A D).trans_eq ?_
  rw [sum_mul,sum_div,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have Z:max c (t i)=c+max 0 (t i-c):=by
    rcases le_total (t i) c with h|h
    · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)];ring
  rw [Z,pow_succ];ring
#print axioms persuasion_joint_convex_budget
#print axioms persuasion_odd_positive_budget
#print axioms persuasion_odd_hinge
end
end DecisionDispatch
