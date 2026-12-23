import MathProofs.OrderValueManySureFinite.ManySureThreePointSharp
namespace ManySure
open OrderValue Set
noncomputable section

/-- Exact result at m=0 follows directly because the second label is
determined as soon as the first one is observed. -/
theorem zero_actual_loss (n p : ℕ) (X : Law n) (Y : Law p) (mx : mu X=1) (my : mu Y=1) :
    actualLoss 0 (stop X) (stop Y)=0 := by
  rw [finite_actual_formula 0 X Y mx my]
  set x:=stop X 1-1
  set y:=stop Y 1-1
  have x0 : 0≤x := by dsimp [x];linarith [stop_ge_mu X 1,mx]
  have y0 : 0≤y := by dsimp [y];linarith [stop_ge_mu Y 1,my]
  have d : 0<(2:ℝ)+x+y := by positivity
  unfold hidden revealed hn rn
  simp only [Nat.cast_zero,Finset.range_zero,Finset.sum_empty,zero_div,zero_mul,add_zero,zero_add,one_mul]
  field_simp [d.ne']
  <;> ring

#print axioms exact_env_sup
#print axioms loss_common_quantile
#print axioms exact_endpoint_sup
#print axioms Quad.best_dominates
#print axioms exactScaled_eq
#print axioms exact_integrable_scaled_loss
#print axioms exact_integrable_retention
#print axioms exact_integrable_nonattainment
#print axioms zero_actual_loss
#print axioms three_loss_sup_eq
#print axioms exact_three_point_retention
end
end ManySure
