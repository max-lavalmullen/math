import MathProofs.DecisionDispatchSubsetTilt
import MathProofs.DecisionDispatchExactValue
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
theorem coeff_uniform_expect (f:(J→Bool)→ℝ) (S:Finset J):
    walshCoeff f S=∑ x:J→Bool,uniformFacts x*f x*walsh S x := by
  unfold walshCoeff uniformFacts
  rw [sum_div]
  apply sum_congr rfl;intro x _;ring
theorem square_high_walsh_zero (S:Finset J) (h:2<S.card):
    (∑ x:J→Bool,uniformFacts x*(∑ i,bitSign (x i))^2*walsh S x)=0 := by
  have Z(i j:J):
      (∑ x:J→Bool,uniformFacts x*bitSign (x i)*bitSign (x j)*walsh S x)=0:=by
    by_cases ij:i=j
    · subst j
      have E(x:J→Bool):uniformFacts x*bitSign (x i)*bitSign (x i)*walsh S x=
          uniformFacts x*walsh ∅ x*walsh S x:=by cases b:x i <;> norm_num [walsh,bitSign,b] <;> ring
      simp_rw [E]
      rw [walsh_uniform_orthogonal]
      have N:(∅:Finset J)≠S:=by intro H;rw [←H] at h;simp at h
      simp [N]
    · have E(x:J→Bool):uniformFacts x*bitSign (x i)*bitSign (x j)*walsh S x=
          uniformFacts x*walsh {i,j} x*walsh S x:=by
        have H:walsh {i,j} x=bitSign (x i)*bitSign (x j):=by unfold walsh;rw [prod_insert (by simp [ij]),prod_singleton]
        rw [H];ring
      simp_rw [E]
      rw [walsh_uniform_orthogonal]
      have N:({i,j}:Finset J)≠S:=by intro H;rw [←H] at h;simp [ij] at h
      simp [N]
  calc
    _ = ∑ x:J→Bool,∑ i:J,∑ j:J,uniformFacts x*bitSign (x i)*bitSign (x j)*walsh S x := by
      apply sum_congr rfl;intro x _
      rw [pow_two,sum_mul]
      simp_rw [mul_sum]
      rw [sum_mul]
      apply sum_congr rfl;intro i _
      rw [sum_mul]
      apply sum_congr rfl;intro j _;ring
    _ = ∑ i:J,∑ j:J,∑ x:J→Bool,uniformFacts x*bitSign (x i)*bitSign (x j)*walsh S x:=by
      rw [sum_comm]
      apply sum_congr rfl;intro i _
      rw [sum_comm]
    _=0:=by simp_rw [Z,sum_const_zero]
theorem quadratic_baseline_high_zero (r d:ℝ) (S:Finset J) (h:2<S.card):
    walshCoeff (fun x:J→Bool=>d+r*factSquare x/(Fintype.card J:ℝ)) S=0 := by
  rw [coeff_uniform_expect]
  have C:∑ x:J→Bool,uniformFacts x*walsh S x=0:=by
    have H:=walsh_uniform_orthogonal (∅:Finset J) S
    have N:(∅:Finset J)≠S:=by intro E;rw [←E] at h;simp at h
    simpa [walsh,N] using H
  calc
    _ = ∑ x:J→Bool,(d*(uniformFacts x*walsh S x)+(r/(Fintype.card J:ℝ))*(uniformFacts x*(∑ i,bitSign (x i))^2*walsh S x)):=by
      apply sum_congr rfl;intro x _
      simp only [factSquare,factMagnitude,sq_abs];ring
    _=0:=by rw [sum_add_distrib,←mul_sum,←mul_sum,C,square_high_walsh_zero S h];ring
#print axioms coeff_uniform_expect
#print axioms square_high_walsh_zero
#print axioms quadratic_baseline_high_zero
end
end DecisionDispatch
