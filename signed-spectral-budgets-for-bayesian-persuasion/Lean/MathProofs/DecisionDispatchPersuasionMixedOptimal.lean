import MathProofs.DecisionDispatchPersuasionMixedExample
import MathProofs.DecisionDispatchPersuasionCubicSignal
namespace DecisionDispatch
open Finset
noncomputable section
/-- A supporting price equals the exact cost of the mixed witness. -/
theorem persuasion_mixed_optimal_price :
    ∃ r d:ℝ, 0<r ∧ r<1/4 ∧ 0<d ∧ d<2 ∧
      d*(1/2+2*r)=1 ∧
      persuasionCubicTangent d (-1/4) (-1/4)+(1/2)*persuasionCubicTangent d r (1/4)
        =(5-Real.sqrt 3)/32:=by
  obtain ⟨r,a,b,d,rp,rq,ap,bp,AB,M,T,dp,dq,H,C,_,_⟩:=persuasion_mixed_interior_example
  have E:persuasionCubic d (1/2)=persuasionCubicTangent d r (1/2):=by
    have G:=persuasion_cubic_tangent_gap d (1/2) r
    rw [H,sub_self,mul_zero] at G
    linarith
  have F:persuasionCubicTangent d r r=persuasionCubic d r:=by
    unfold persuasionCubicTangent;ring
  have G:(1/2:ℝ)*persuasionCubicTangent d r (1/4)=
      a*persuasionCubic d r+b*persuasionCubic d (1/2):=by
    rw [E,←F]
    unfold persuasionCubicTangent
    linear_combination (persuasionCubic d r-(2*r-3*d*r^2)*r)*(-AB)+(2*r-3*d*r^2)*(-M)
  refine ⟨r,d,rp,rq,dp,dq,H,?_⟩
  rw [G]
  unfold persuasionCubicTangent persuasionCubic
  push_cast
  linear_combination C-d*T

/-- Exact global cost lower bound for all finite raw state laws producing
the two indicated posterior demands, including arbitrary hidden residual
mass. The oriented state x=-t is used here. -/
theorem persuasion_mixed_global_optimality {I:Type} [Fintype I]
    (u v h x:I→ℝ) (un:∀ i,0≤u i) (vn:∀ i,0≤v i) (hn:∀ i,0≤h i)
    (xl:∀ i,-1/2≤x i) (xu:∀ i,x i≤1/2)
    (um:∑ i,u i=1) (vm:∑ i,v i=1/2)
    (uy:∑ i,u i*x i= -1/4) (vy:∑ i,v i*x i=1/8)
    (bal:∑ i,(u i+v i+h i)*(x i)^3=0):
    (5-Real.sqrt 3)/32≤∑ i,(u i+v i+h i)*(x i)^2:=by
  obtain ⟨r,d,rp,rq,dp,dq,R,E⟩:=persuasion_mixed_optimal_price
  have A:=persuasion_cubic_signal_bound u x d (1/2) (-1/4) (-1/4) un xu dp.le
    (by ring_nf;norm_num) (by rw [um,uy];ring)
  have B:=persuasion_cubic_signal_bound v x d (1/2) r (1/4) vn xu dp.le
    R.le (by rw [vm,vy];ring)
  rw [um,one_mul] at A
  rw [vm] at B
  have N:∀ i,0≤persuasionCubic d (x i):=by
    intro i
    unfold persuasionCubic
    exact mul_nonneg (sq_nonneg _) (by nlinarith [mul_le_mul_of_nonneg_left (xu i) dp.le])
  have H:0≤∑ i,h i*persuasionCubic d (x i):=sum_nonneg fun i _=>mul_nonneg (hn i) (N i)
  have C:(∑ i,(u i+v i+h i)*persuasionCubic d (x i))=
      ∑ i,(u i+v i+h i)*(x i)^2:=by
    unfold persuasionCubic
    have Q:(∑ i,(u i+v i+h i)*(x i)^2*(1-d*x i))=
       (∑ i,(u i+v i+h i)*(x i)^2)-d*(∑ i,(u i+v i+h i)*x i^3):=by
      rw [mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro i _;ring
    simp_rw [←mul_assoc]
    rw [Q,bal,mul_zero,sub_zero]
  rw [←C,E.symm]
  simp_rw [add_mul,sum_add_distrib]
  linarith
#print axioms persuasion_mixed_optimal_price
#print axioms persuasion_mixed_global_optimality
end
end DecisionDispatch
