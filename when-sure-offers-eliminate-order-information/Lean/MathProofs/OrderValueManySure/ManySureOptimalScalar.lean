import MathProofs.OrderValueManySure.ManySureEnvelope
namespace ManySure
noncomputable section

def ystar : ℝ := (2-2*c)/(3*c+2)
def xstar : ℝ := ystar/(1+ystar)
def kstar : ℝ := raw ystar xstar

theorem c_lt_one : c<1 := by
  have H := c_properties
  by_contra! h
  nlinarith [sq_nonneg (c-1)]

theorem ystar_bounds : 0<ystar ∧ ystar<1 := by
  unfold ystar
  have H := c_properties.1
  have P : 0<3*c+2 := by linarith
  exact ⟨div_pos (by linarith [c_lt_one]) P,(div_lt_iff₀ P).2 (by linarith)⟩

theorem xstar_bounds : 0<xstar ∧ xstar<ystar := by
  unfold xstar
  have H := ystar_bounds.1
  have P : 0<1+ystar := by linarith
  refine ⟨div_pos H P,(div_lt_iff₀ P).2 ?_⟩
  nlinarith [mul_pos H H]

theorem xstar_raw : raw xstar ystar=0 := by
  unfold raw xstar
  field_simp [show 1+ystar≠0 by linarith [ystar_bounds.1]]
  <;> ring

theorem kstar_bounds : 0<kstar ∧ kstar<ystar := by
  unfold kstar raw
  have hx := xstar_bounds
  have hy := ystar_bounds
  constructor
  · nlinarith [mul_pos hx.1 hy.1]
  · nlinarith [mul_pos (sub_pos.mpr hy.2) hx.1]

theorem opt_gap_exact : gap xstar ystar kstar=0 := by
  have hs : raw xstar ystar+raw ystar xstar=2*xstar*ystar := by unfold raw; ring
  rw [xstar_raw,zero_add] at hs
  have H : kstar=2*xstar*ystar := hs
  rw [H]
  unfold xstar
  have hp : 0<1+ystar := by linarith [ystar_bounds.1]
  have hc := c_properties
  have hdisc : (4*c-4)^2=4*(3*c+2)*(2*c) := by nlinarith [hc.2.2]
  have ha : 0<3*c+2 := by linarith [hc.1]
  have hlin : 2*(3*c+2)*ystar+(4*c-4)=0 := by unfold ystar; field_simp [ha.ne']; ring
  have hsq : (3*c+2)*((3*c+2)*ystar^2+(4*c-4)*ystar+2*c)=0 := by
    calc
      _ = ((2*(3*c+2)*ystar+(4*c-4))^2)/4 := by linear_combination -hdisc/4
      _ = 0 := by rw [hlin]; norm_num
  have hz : (3*c+2)*ystar^2+(4*c-4)*ystar+2*c=0 := (mul_eq_zero.mp hsq).resolve_left ha.ne'
  have he : (1+ystar)*gap (ystar/(1+ystar)) ystar (2*(ystar/(1+ystar))*ystar) =
      (3*c+2)*ystar^2+(4*c-4)*ystar+2*c := by
    unfold gap; field_simp [hp.ne']; ring
  rw [hz] at he
  exact (mul_eq_zero.mp he).resolve_left hp.ne'

theorem exact_coefficient : 2*(xstar+ystar-kstar)/(2+xstar+ystar+kstar)=c := by
  have H := opt_gap_exact
  unfold gap at H
  have hd : 0<2+xstar+ystar+kstar := by
    have := xstar_bounds.1
    have := ystar_bounds.1
    have := kstar_bounds.1
    positivity
  apply (div_eq_iff hd.ne').2
  linarith

#print axioms exact_coefficient
end
end ManySure
