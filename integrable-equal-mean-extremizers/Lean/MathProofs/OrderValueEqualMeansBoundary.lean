import MathProofs.OrderValueEqualMeansScalar

namespace OrderValue
noncomputable section

def equalFrontierLambda : ℝ := (23+4*Real.sqrt 34)/6
def equalFrontierC : ℝ := (Real.sqrt 34-2)/5

theorem equalFrontier_lambda_range :
    (772/100:ℝ) ≤ equalFrontierLambda ∧ equalFrontierLambda ≤ 7721/1000 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤34 by norm_num)
  have hp := Real.sqrt_nonneg 34
  have l : (583/100:ℝ) ≤ Real.sqrt 34 := by
    by_contra! H
    nlinarith [sq_nonneg ((583/100:ℝ)-Real.sqrt 34)]
  have u : Real.sqrt 34 ≤ (58315/10000:ℝ) := by
    by_contra! H
    nlinarith [sq_nonneg (Real.sqrt 34-(58315/10000:ℝ))]
  unfold equalFrontierLambda
  constructor <;> linarith

/-- At the conjectural equal-mean constant the boundary numerator factors
exactly as a square. This is a boundary result, not the global bound. -/
theorem equal_frontier_boundary_square (c : ℝ) :
    5*c^2+15*c+12-2*equalFrontierLambda*c*(3-c)=
      (5+2*equalFrontierLambda)*(c-equalFrontierC)^2 := by
  have R := Real.sq_sqrt (show (0:ℝ)≤34 by norm_num)
  unfold equalFrontierLambda equalFrontierC
  linear_combination ((-4/75 : ℝ)*Real.sqrt 34+(8/15:ℝ)*c-22/75)*R

theorem equal_frontier_boundary_nonneg (c : ℝ) :
    0≤5*c^2+15*c+12-2*equalFrontierLambda*c*(3-c) := by
  rw [equal_frontier_boundary_square]
  exact mul_nonneg (by linarith [equalFrontier_lambda_range.1]) (sq_nonneg _)

#print axioms equal_frontier_boundary_nonneg
end
end OrderValue
