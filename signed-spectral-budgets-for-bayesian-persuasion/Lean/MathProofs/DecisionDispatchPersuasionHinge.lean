import Mathlib
namespace DecisionDispatch
open Finset
noncomputable section
variable {I:Type} [Fintype I]
/-- Localized convex hinge cost controls the mass of an obedient action.
The measure may be a subprobability, including randomized recommendations. -/
theorem persuasion_hinge_moment (w t:I→ℝ) (wn:∀ i,0≤w i) (c a:ℝ)
    (ca:c<a) (h: a*(∑ i,w i)≤∑ i,w i*t i) (m:ℕ):
    (∑ i,w i)*(a-c)^m≤∑ i,w i*(max 0 (t i-c))^m:=by
  let M:=∑ i,w i
  have M0:0≤M:=sum_nonneg fun i _=>wn i
  by_cases hM:M=0
  · have E:∀ i,w i=0:=by
      intro i
      have L:w i≤M:=single_le_sum (fun j _=>wn j) (mem_univ i)
      linarith [wn i]
    simp [E]
  have MP:0<M:=lt_of_le_of_ne M0 (Ne.symm hM)
  let v(i:I):ℝ:=w i/M
  have V:∑ i,v i=1:=by unfold v;rw [←sum_div];exact div_self hM
  let x(i:I):ℝ:=max 0 (t i-c)
  have X:∀ i,0≤x i:=fun i=>le_max_left _ _
  have A:(a-c)≤∑ i,v i*x i:=by
    have L:∑ i,w i*(t i-c)≤∑ i,w i*x i:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (le_max_right _ _) (wn i)
    have H:(a-c)*M≤∑ i,w i*x i:=by
      simp_rw [mul_sub,sum_sub_distrib,←sum_mul] at L
      unfold M at *
      nlinarith
    have Q: (∑ i,v i*x i)=(∑ i,w i*x i)/M:=by
      rw [sum_div]
      apply sum_congr rfl;intro i _;unfold v;ring
    rw [Q]
    exact (le_div_iff₀ MP).mpr H
  have J: (∑ i,v i*x i)^m≤∑ i,v i*(x i)^m:=by
    simpa [smul_eq_mul] using (convexOn_pow (𝕜:=ℝ) m).map_sum_le
      (t:=univ) (w:=v) (p:=x) (fun i _=>div_nonneg (wn i) M0) V (fun i _=>X i)
  have P: (a-c)^m≤∑ i,v i*(x i)^m:=(pow_le_pow_left₀ (sub_nonneg.mpr ca.le) A m).trans J
  have R:=mul_le_mul_of_nonneg_left P M0
  have Q:M*(∑ i,v i*(x i)^m)=∑ i,w i*(x i)^m:=by
    rw [mul_sum]
    apply sum_congr rfl;intro i _;unfold v;field_simp [hM]
  rw [Q] at R
  simpa [M,x,mul_assoc] using R
#print axioms persuasion_hinge_moment
end
end DecisionDispatch
