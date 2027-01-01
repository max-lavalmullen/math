import MathProofs.DecisionDispatchBiasedTailDual
import MathProofs.DecisionDispatchGeneralSupport
namespace DecisionDispatch
open Finset
noncomputable section
/-- Complete two-point dual: pair inequalities at all negative/positive
points are equivalent to one common affine majorant. No smoothness or
compactness assumption is required for this implication. -/
theorem biased_pair_affine_dual (g:ℝ  →  ℝ) (p C:ℝ) (hp:0<p) (hp1:p<1)
    (g0:g 0 ≤ C)
    (pair:∀ x,-p ≤ x  →  x<0  →  ∀ y,0<y  →  y ≤ 1-p  →  y*g x-x*g y ≤ (y-x)*C):
    ∃ D:ℝ,∀ t,-p ≤ t  →  t ≤ 1-p  →  g t ≤ C+D*t:=by
  have Q(x y:ℝ) (hx:-p ≤ x) (hx0:x<0) (hy:0<y) (hy1:y ≤ 1-p):
      (g y-C)/y ≤ (g x-C)/x:=by
    apply (le_div_iff_of_neg hx0).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hy).mpr
    have H:=pair x hx hx0 y hy hy1
    nlinarith
  let A:Set ℝ:=(fun y:ℝ=>(g y-C)/y) '' Set.Ioc 0 (1-p)
  have ne:A.Nonempty:=⟨(g (1-p)-C)/(1-p),⟨1-p,⟨by linarith,le_rfl⟩,rfl⟩⟩
  have bounded:BddAbove A:=by
    refine ⟨(g (-p)-C)/(-p),?_⟩
    rintro z ⟨y,hy,rfl⟩
    exact Q (-p) y le_rfl (by linarith) hy.1 hy.2
  let D:=sSup A
  refine ⟨D,?_⟩
  intro t lo hi
  rcases lt_trichotomy t 0 with h|h|h
  · have U:D ≤ (g t-C)/t:=by
      apply csSup_le ne
      rintro z ⟨y,hy,rfl⟩
      exact Q t y lo h hy.1 hy.2
    have W: g t-C ≤ D*t:=(le_div_iff_of_neg h).mp U
    linarith
  · subst t;simpa using g0
  · have W:(g t-C)/t ≤ D:=le_csSup bounded ⟨t,⟨h,hi⟩,rfl⟩
    have V:g t-C ≤ D*t:=(div_le_iff₀ h).mp W
    linarith
theorem biased_affine_implies_pair (g:ℝ  →  ℝ) (p C D:ℝ)
    (H:∀ t,-p ≤ t  →  t ≤ 1-p  →  g t ≤ C+D*t)
    (hp:0<p) (hp1:p<1) (x y:ℝ) (hx:-p ≤ x) (hx0:x<0) (hy:0<y) (hy1:y ≤ 1-p):
    y*g x-x*g y ≤ (y-x)*C:=by
  have A:=mul_le_mul_of_nonneg_left (H x hx (by linarith)) hy.le
  have B:=mul_le_mul_of_nonneg_left (H y (by linarith) hy1) (neg_nonneg.mpr hx0.le)
  nlinarith
/-- A pair attains its own support-function value at total weighted
budget B and exactly zero signed mean. -/
theorem biased_balanced_pair_attained (g:ℝ  →  ℝ) (x y B:ℝ) (hx:x<0) (hy:0<y) (hB:0 ≤ B):
    ∃ w t:Bool  →  ℝ,(∀ i,0 ≤ w i)∧(∀ i,t i=x∨t i=y)∧
      (∑ i,w i=B)∧(∑ i,w i*t i=0)∧
      ∑ i,w i*g (t i)=B*((y*g x-x*g y)/(y-x)):=by
  let w:Bool  →  ℝ:=fun b=>if b then B*(-x)/(y-x) else B*y/(y-x)
  let t:Bool  →  ℝ:=fun b=>if b then y else x
  have P:0<y-x:=by linarith
  refine ⟨w,t,?_,?_,?_,?_,?_⟩
  · have X:0 ≤  -x:=neg_nonneg.mpr hx.le
    intro i;cases i <;> simp only [w,if_true,if_false,Bool.false_eq_true] <;> positivity
  · intro i;cases i <;> simp [t]
  · simp only [Fintype.sum_bool,w,if_true,if_false,Bool.false_eq_true]
    field_simp [P.ne'];ring
  · simp only [Fintype.sum_bool,w,t,if_true,if_false,Bool.false_eq_true]
    field_simp [P.ne'];ring
  · simp only [Fintype.sum_bool,w,t,if_true,if_false,Bool.false_eq_true]
    field_simp [P.ne'];ring
#print axioms biased_pair_affine_dual
#print axioms biased_affine_implies_pair
#print axioms biased_balanced_pair_attained
end
end DecisionDispatch
