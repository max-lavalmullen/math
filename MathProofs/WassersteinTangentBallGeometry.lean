import Mathlib.Analysis.InnerProductSpace.Basic

open Metric
open scoped InnerProductSpace
namespace MathProofs.WassersteinTangentBallGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exterior tangent ball is not merely disjoint: finite quadratic contact supplies
    a uniform gap on every sphere about the touching point. -/
theorem exterior_tangent_ball_squared_separation {p x n : E} {r M : ℝ}
    (hr : 0 < r) (hn : ‖n‖ = 1)
    (hside : -(M * dist x p ^ 2) ≤ ⟪x-p,n⟫_ℝ) :
    r^2 + (1-2*r*M)*dist x p ^ 2 ≤ dist x (p-r • n)^2 := by
  have eq : x-(p-r • n) = (x-p)+r • n := by abel
  rw [dist_eq_norm x (p-r • n),eq,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
    abs_of_pos hr,hn,mul_one,real_inner_smul_right,← dist_eq_norm]
  have H := mul_le_mul_of_nonneg_left hside (show 0 ≤ 2*r by positivity)
  nlinarith only [H]

theorem exterior_tangent_ball_distance_bounds {p x n : E} {r M : ℝ}
    (hr : 0 < r) (hn : ‖n‖ = 1) (hM : 2*r*M ≤ 1)
    (hside : -(M * dist x p ^ 2) ≤ ⟪x-p,n⟫_ℝ) :
    r ≤ dist x (p-r • n) ∧ dist x (p-r • n) - r ≤ dist x p := by
  have H := exterior_tangent_ball_squared_separation hr hn hside
  have Hp : 0 ≤ (1-2*r*M)*dist x p ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have ha : r ≤ dist x (p-r • n) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    linarith
  refine ⟨ha,?_⟩
  have hb : dist p (p-r • n) = r := by
    rw [dist_eq_norm,show p-(p-r • n) = r • n by abel,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn,mul_one]
  linarith [dist_triangle x p (p-r • n)]

theorem exterior_tangent_ball_uniform_outer_gap {p x n : E} {r M ρ : ℝ}
    (hr : 0 < r) (hn : ‖n‖ = 1) (hM : 2*r*M ≤ 1/2)
    (hside : -(M * dist x p ^ 2) ≤ ⟪x-p,n⟫_ℝ)
    (hρ : 0 ≤ ρ) (hx : ρ ≤ dist x p) :
    Real.sqrt (r^2 + ρ^2/2) ≤ dist x (p-r • n) := by
  have H := exterior_tangent_ball_squared_separation hr hn hside
  have hsq : ρ^2 ≤ dist x p ^ 2 := pow_le_pow_left₀ hρ hx 2
  have Hc : (1/2:ℝ) * dist x p ^ 2 ≤ (1-2*r*M)*dist x p ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  apply (Real.sqrt_le_iff).2
  exact ⟨dist_nonneg,by linarith⟩

#print axioms exterior_tangent_ball_squared_separation
#print axioms exterior_tangent_ball_distance_bounds
#print axioms exterior_tangent_ball_uniform_outer_gap
end MathProofs.WassersteinTangentBallGeometry
