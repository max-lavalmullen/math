import MathProofs.CorrelationGapDiffuseSureAlgebraCore
import MathProofs.CorrelationGapDiffuseSureBernstein
namespace MathProofs.DiffuseTwoSure
noncomputable section
set_option maxHeartbeats 0
/-- Polynomial identity after the rational square parametrization. -/
theorem polynomial_identity (z w:ℝ):
    let q:=1+z^2/2
    let t:ℝ:=(1+w*z^2/2)/q
    let u:=z*t
    let v:=t*q
    P z w=6*(lambdaLower*Rcurved u v-Dcurved u v t)*q^3:=by
  dsimp
  have Q:0<1+z^2/2:=by positivity
  unfold P lambdaLower Rcurved Dcurved
  field_simp [ne_of_gt Q] <;> ring

theorem curved_bound (z w:ℝ)(hz:0≤z)(hz':z≤1)(hw:0≤w)(hw':w≤1):
    let q:=1+z^2/2
    let t:ℝ:=(1+w*z^2/2)/q
    let u:=z*t
    let v:=t*q
    Dcurved u v t≤lambdaLower*Rcurved u v:=by
  dsimp
  have Q:0<1+z^2/2:=by positivity
  have E:=polynomial_identity z w
  dsimp at E
  have K:=square_nonneg z w hz hz' hw hw'
  rw [E] at K
  by_contra! X
  have T:=mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num : 0<(6:ℝ)) (sub_neg.mpr X)) (pow_pos Q 3)
  exact (not_lt_of_ge K) T

#print axioms polynomial_identity
#print axioms curved_bound
end
end MathProofs.DiffuseTwoSure
