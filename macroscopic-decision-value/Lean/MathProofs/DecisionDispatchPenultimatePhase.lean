import Mathlib.Tactic
namespace DecisionDispatch
noncomputable section
def fallingRatio₂ (n l:ℝ):ℝ:=(n-1)*(l-1)/(n-2)
def fallingRatio₃ (n l:ℝ):ℝ:=(n-1)*(n-2)*(l-1)*(l-2)/((n-2)*(n-3))
def fallingRatio₄ (n l:ℝ):ℝ:=(n-1)*(n-2)*(n-3)*(l-1)*(l-2)*(l-3)/((n-2)*(n-3)*(n-4))
def rawRatio₂ (n l:ℝ):ℝ:=1+fallingRatio₂ n l
def rawRatio₃ (n l:ℝ):ℝ:=1+3*fallingRatio₂ n l+fallingRatio₃ n l
def rawRatio₄ (n l:ℝ):ℝ:=1+7*fallingRatio₂ n l+6*fallingRatio₃ n l+fallingRatio₄ n l
def penultimateResidual (n l:ℝ):ℝ:=
  rawRatio₂ n l*(n^2-4*n*rawRatio₂ n l+4*rawRatio₃ n l)-
    (n^2*rawRatio₂ n l-4*n*rawRatio₃ n l+4*rawRatio₄ n l)
/-- After setting the top-parity affine cell coefficient to zero, the
next even Fourier-level residual has an explicit nonzero factor. -/
theorem penultimate_residual_factor (n l:ℝ) (hn:6≤n):
    penultimateResidual n l=
      -4*(l-1)*(n-1)*(n-1-l)*(n^2-3*n+4-2*l*(n-2))/
        ((n-4)*(n-3)*(n-2)^2) := by
  have h2:n-2≠0:=by linarith
  have h3:n-3≠0:=by linarith
  have h4:n-4≠0:=by linarith
  unfold penultimateResidual rawRatio₂ rawRatio₃ rawRatio₄ fallingRatio₂ fallingRatio₃ fallingRatio₄
  field_simp
  ring
/-- The residual is strictly negative at every interior top-parity root. -/
theorem penultimate_residual_nonzero (n l:ℝ) (hn:6≤n) (hl:2≤l) (hu:2*l≤n-2):
    penultimateResidual n l<0 := by
  rw [penultimate_residual_factor n l hn]
  have h1:0<l-1:=by linarith
  have h2:0<n-1:=by linarith
  have h3:0<n-1-l:=by linarith
  have h4:0<n^2-3*n+4-2*l*(n-2):=by
    have H:=mul_nonneg (sub_nonneg.mpr hu) (show 0≤n-2 by linarith)
    nlinarith
  apply div_neg_of_neg_of_pos
  · have Z:=mul_pos (mul_pos (mul_pos (mul_pos (by norm_num:0<(4:ℝ)) h1) h2) h3) h4
    nlinarith
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero (by linarith))
#print axioms penultimate_residual_factor
#print axioms penultimate_residual_nonzero
end
end DecisionDispatch
