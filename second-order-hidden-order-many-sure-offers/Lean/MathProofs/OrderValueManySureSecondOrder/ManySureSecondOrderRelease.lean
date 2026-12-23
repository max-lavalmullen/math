import MathProofs.OrderValueManySureSecondOrder.ManySureSecondOrderLocation
import MathProofs.OrderValueManySureSecondOrder.ManySureMonotoneOne
namespace ManySure
open Filter Topology Set
noncomputable section

def rho (m : ℕ) : ℝ := 1-exactScaled m/((m:ℝ)+1)
theorem rho_glb (m : ℕ) (hm : 0<m) : IsGLB (retentionSet m) (rho m) :=
  exact_integrable_retention m hm
theorem rho_strict (m : ℕ) (hm : 0<m) : rho m<rho (m+1) := by
  unfold rho
  push_cast
  rw [show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
  exact exact_retention_strict m hm
theorem rho_second_order :
    Tendsto (fun m:ℕ=> Real.sqrt (m:ℝ)*(((m:ℝ)+1)*(rho m-1)+c)) atTop (𝓝 secondG) := by
  apply second_order_limit.congr
  intro m
  unfold rho scale
  field_simp [show (m:ℝ)+1≠0 by positivity]
  <;> ring

theorem ys_explicit : ys=(Real.sqrt 11-1)/5 := by
  have P:0<3*c+2:=by linarith [c_properties.1]
  unfold ys
  rw [div_eq_div_iff P.ne' (by norm_num : (5:ℝ)≠0)]
  unfold c
  nlinarith [Real.sq_sqrt (show (0:ℝ)≤11 by norm_num)]

#print axioms rho_glb
#print axioms rho_strict
#print axioms rho_second_order
#print axioms ys_explicit
#print axioms second_order_integrable
#print axioms maximizing_y_rate
#print axioms maximizing_index_limits
end
end ManySure
