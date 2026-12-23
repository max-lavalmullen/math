import MathProofs.OrderValueFourBernoulli.BernVertexChecker
namespace FourBernoulliIntervals
open OrderValue
noncomputable section

theorem eq4_sorted_boundary_equality :
 eq4Rho (Real.sqrt 3)*
 r4F (eq4BernW 0) (eq4BernW (eq4Q (Real.sqrt 3))) (eq4BernW (eq4P (Real.sqrt 3))) (eq4BernW 1)=
 h4F (eq4BernW 0) (eq4BernW (eq4Q (Real.sqrt 3))) (eq4BernW (eq4P (Real.sqrt 3))) (eq4BernW 1) := by
 let r:=Real.sqrt (3:ℝ)
 have hr : r^2=3 := Real.sq_sqrt (by norm_num)
 have D : eq4BernW 1=eq4D := by funext t; simp [eq4BernW,eq4D,max_comm]
 rw [h4_eq4_swap12 (eq4BernW 0) (eq4BernW (eq4Q r)) (eq4BernW (eq4P r)) (eq4BernW 1),
     r4_eq4_swap12 (eq4BernW 0) (eq4BernW (eq4Q r)) (eq4BernW (eq4P r)) (eq4BernW 1),
     eq4BernW_zero,D]
 obtain ⟨H,R⟩ := equal_four_candidate_payoffs r hr eq4_candidate_rational_bounds.1 eq4_candidate_rational_bounds.2
 change h4F eq4A (eq4BernW (eq4P r)) (eq4BernW (eq4Q r)) eq4D=4/3+r/3 at H
 change r4F eq4A (eq4BernW (eq4P r)) (eq4BernW (eq4Q r)) eq4D=19/12+2*r/9 at R
 rw [H,R]
 unfold eq4Rho
 nlinarith only [hr]

#print axioms eq4_sorted_boundary_equality
end
end FourBernoulliIntervals
