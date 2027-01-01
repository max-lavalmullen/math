import MathProofs.DecisionDispatchPenultimatePhase
namespace DecisionDispatch
noncomputable section
def fallingRatio₅ (n l:ℝ):ℝ:= (n-1)*(n-2)*(n-3)*(n-4)*(l-1)*(l-2)*(l-3)*(l-4)/((n-2)*(n-3)*(n-4)*(n-5))
def rawRatio₅ (n l:ℝ):ℝ:=1+15*fallingRatio₂ n l+25*fallingRatio₃ n l+10*fallingRatio₄ n l+fallingRatio₅ n l
def oddX (n l:ℝ):ℝ:=n-2*rawRatio₂ n l
def oddY (n l:ℝ):ℝ:=n*rawRatio₂ n l-2*rawRatio₃ n l
def oddU (n l:ℝ):ℝ:=n^3-6*n^2*rawRatio₂ n l+12*n*rawRatio₃ n l-8*rawRatio₄ n l
def oddV (n l:ℝ):ℝ:=n^3*rawRatio₂ n l-6*n^2*rawRatio₃ n l+12*n*rawRatio₄ n l-8*rawRatio₅ n l
def oddResidual (n l:ℝ):ℝ:=oddY n l*oddU n l-oddX n l*oddV n l
def oddRoot (n l:ℝ):ℝ:=
    (4*l^2*n-8*l^2-4*l*n^2+10*l*n-6*l+n^3-3*n^2+2*n+2)/
      (2*(n-2)*(l-n+1)*(2*l-n+1))
theorem odd_cell_residual_factor (n l:ℝ) (hn:7≤n):
    oddResidual n l =
      -4*(l-1)*(n-1)*(n-1-l)*(n-1-2*l)*
      ((n-1)*(n-3)*((n-1-2*l)^2-1)+6*(n-2)*(n-1-2*l)+12)/
      ((n-5)*(n-4)*(n-3)^2*(n-2)) := by
  have h2:n-2≠0:=by linarith
  have h3:n-3≠0:=by linarith
  have h4:n-4≠0:=by linarith
  have h5:n-5≠0:=by linarith
  unfold oddResidual oddX oddY oddU oddV rawRatio₂ rawRatio₃ rawRatio₄ rawRatio₅ fallingRatio₂ fallingRatio₃ fallingRatio₄ fallingRatio₅
  field_simp
  ring
theorem odd_cell_residual_strict (n l:ℝ) (hn:7≤n) (hl:2≤l) (hu:2*l≤n-3):
    oddResidual n l<0 := by
  rw [odd_cell_residual_factor n l hn]
  have H:2≤n-1-2*l:=by linarith
  have D:0≤(n-1-2*l)^2-1:=by nlinarith
  have P:0≤(n-1)*(n-3)*((n-1-2*l)^2-1):=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) D
  have Q:0≤6*(n-2)*(n-1-2*l):=mul_nonneg (by nlinarith) (by linarith)
  apply div_neg_of_neg_of_pos
  · have z:0<4*(l-1)*(n-1)*(n-1-l)*(n-1-2*l):=by
      exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)) (by linarith)
    have T:=mul_pos z (show 0<(n-1)*(n-3)*((n-1-2*l)^2-1)+6*(n-2)*(n-1-2*l)+12 by linarith)
    nlinarith
  · exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero (by linarith))) (by linarith)
theorem odd_interior_cell_root (n l q:ℝ) (hn:7≤n) (hl:2≤l) (hu:2*l≤n-3):
    oddX n l*(n+1-2*n*q)-2*(1-q)*oddY n l=0 ↔ q=oddRoot n l := by
  have h2:n-2≠0:=by linarith
  have h3:n-3≠0:=by linarith
  have ha:l-n+1≠0:=by linarith
  have hb:2*l-n+1≠0:=by linarith
  have E:oddX n l*(n+1-2*n*q)-2*(1-q)*oddY n l=
    -((n-1)*2*(l-n+1)*(2*l-n+1)/(n-3))*(q-oddRoot n l):=by
    unfold oddX oddY rawRatio₂ rawRatio₃ fallingRatio₂ fallingRatio₃ oddRoot
    field_simp
    ring
  rw [E]
  have ne: -((n-1)*2*(l-n+1)*(2*l-n+1)/(n-3))≠0 := by
    apply neg_ne_zero.mpr
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by norm_num)) ha) hb) h3
  exact ⟨fun e=>sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ne),fun e=>by rw [e,sub_self,mul_zero]⟩
theorem odd_last_cell_nonzero (n l q:ℝ) (hn:5≤n) (hl:2*l=n-1):
    oddX n l*(n+1-2*n*q)-2*(1-q)*oddY n l= -(n-1)/(n-2) := by
  have h2:n-2≠0:=by linarith
  have h3:n-3≠0:=by linarith
  have L:l=(n-1)/2:=by linarith
  rw [L]
  unfold oddX oddY rawRatio₂ rawRatio₃ fallingRatio₂ fallingRatio₃
  field_simp
  ring
theorem odd_root_inside_cell (n l:ℝ) (hn:7≤n) (hl:2≤l) (hu:2*l≤n-3):
    (n-2*l-1)/(2*(n-l-1)) < oddRoot n l ∧
      oddRoot n l < (n-2*l+1)/(2*(n-l)) := by
  have h2:n-2≠0:=by linarith
  have ha:l-n+1≠0:=by linarith
  have hb:2*l-n+1≠0:=by linarith
  have hc:n-l-1≠0:=by linarith
  have hd:n-l≠0:=by linarith
  have E:oddRoot n l-(n-2*l-1)/(2*(n-l-1)) =
      (n^2-3*n+4-2*l*(n-1))/(2*(n-2)*(n-1-l)*(n-1-2*l)) := by
    unfold oddRoot
    field_simp [show n-1-l≠0 by linarith,show n-1-2*l≠0 by linarith]
    ring
  have F:(n-2*l+1)/(2*(n-l))-oddRoot n l =
      (l-1)*(n^2-n+2-2*l*(n-1))/(2*(n-l)*(n-2)*(n-1-l)*(n-1-2*l)) := by
    unfold oddRoot
    field_simp [show n-1-l≠0 by linarith,show n-1-2*l≠0 by linarith]
    ring
  have P:=mul_nonneg (sub_nonneg.mpr hu) (show 0≤n-1 by linarith)
  have H:0<n^2-3*n+4-2*l*(n-1):=by nlinarith
  have K:0<n^2-n+2-2*l*(n-1):=by nlinarith
  have U:0<2*(n-2)*(n-1-l)*(n-1-2*l):=
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
  have V:0<2*(n-l)*(n-2)*(n-1-l)*(n-1-2*l):=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)) (by linarith)
  constructor
  · have Z:=div_pos H U;linarith
  · have Z:=div_pos (mul_pos (show 0<l-1 by linarith) K) V;linarith
#print axioms odd_root_inside_cell
#print axioms odd_cell_residual_factor
#print axioms odd_cell_residual_strict
#print axioms odd_interior_cell_root
#print axioms odd_last_cell_nonzero
end
end DecisionDispatch
