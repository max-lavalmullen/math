import MathProofs.OrderValueManySureSecondOrder.ManySureMonotoneLoss
namespace ManySure
open Set Finset
noncomputable section

theorem E_le_alpha (m n : ℕ) (h : n≤m) :
    E n≤((m:ℝ)-1)*α n/2 := by
  have H : (n:ℝ)≤m:=by exact_mod_cast h
  have J:=mul_le_mul_of_nonneg_right (show (n:ℝ)-1≤(m:ℝ)-1 by linarith) (α_nonneg n)
  have E' : E n=((n:ℝ)-1)*α n/2 := by unfold E α;field_simp [(by positivity : (n:ℝ)+1≠0)] <;> ring
  rw [E'];linarith

theorem abstract_ratio (m : ℕ) (x y ka kb Q P E D C : ℝ)
    (H : feasible x y ka kb) (q0 : 0<Q)
    (N : Q*num m x y ka kb=(m:ℝ)*P-E)
    (J : Q*denom m x y ka kb=D+(m:ℝ)*C/2) :
    lossEnv m x y ka kb/((m:ℝ)+1)=lossAt m P E D C := by
  rw [env_ratio m x y ka kb H]
  unfold lossAt
  rw [←N,←J]
  have dp:=denom_pos m x y ka kb H
  field_simp [dp.ne',q0.ne',show (m:ℝ)+1≠0 by positivity]
  <;> ring

theorem diag_step_repr (m r : ℕ) (hr : r<m) (y : ℝ) (hy0 : 0≤y) (hy1 : y<1) :
    qLoss m r y y/((m:ℝ)+1) =
    lossAt m (2*α (r+1)*y*(1-y)) (2*E (r+1)*y*(1-y)) (2+y+y)
        (2+y+y+hinge r y y+hinge r y y) := by
  unfold qLoss
  apply abstract_ratio m y y _ _ 1 _ _ _ _ (unit_feasible r y y hy0 hy1 hy0 hy1) (by norm_num)
  · rw [one_mul,diag_num m r hr y hy0 hy1.le]
    unfold T
    ring
  · rw [one_mul]
    unfold denom;ring

theorem diag_loss_step (m r : ℕ) (hr : r<m) (y : ℝ) (hy0 : 0≤y) (hy1 : y<1) :
    qLoss (m+1) r y y/((m:ℝ)+2)≤qLoss m r y y/((m:ℝ)+1) := by
  have M : 0<m := by omega
  rw [show (m:ℝ)+2=(((m+1:ℕ):ℝ)+1) by push_cast;ring,
    diag_step_repr (m+1) r (by omega) y hy0 hy1,diag_step_repr m r hr y hy0 hy1]
  have Y : 0≤1-y := by linarith
  apply lossAt_step m M
  · have A:=α_nonneg (r+1);positivity
  · have A:=E_nonneg (r+1);positivity
  · positivity
  · have H : 0≤hinge r y y := le_max_left _ _
    linarith
  · have G:=E_le_alpha m (r+1) (by omega)
    have H:=mul_le_mul_of_nonneg_right G (show 0≤2*y*(1-y) by positivity)
    nlinarith only [H]

def bpP (r l : ℕ) (y : ℝ) := y*(α l+α l*α (r+1)*(1-y))
def bpE (r l : ℕ) (y : ℝ) := y*(E l+α l*E (r+1)*(1-y))
def bpD (l : ℕ) (y : ℝ) := (1+α l*y)*(2+bp l y+y)
def bpC (r l : ℕ) (y : ℝ) := (1+α l*y)*(2+bp l y+y+hinge r (bp l y) y+hinge r y (bp l y))

theorem bp_step_repr (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ) (hy0 : 0≤y) (hy1 : y<1) :
    qLoss m r (bp l y) y/((m:ℝ)+1)=lossAt m (bpP r l y) (bpE r l y) (bpD l y) (bpC r l y) := by
  unfold qLoss
  apply abstract_ratio m (bp l y) y _ _ (1+α l*y) _ _ _ _
    (unit_feasible r _ y (bp_nonneg l y hy0) (lt_of_le_of_lt (bp_le_y l y hy0) hy1) hy0 hy1)
    (bp_posden l y hy0)
  · rw [bp_num m r l hr hl y hy0 hy1.le]
    unfold bpP bpE T
    ring
  · unfold denom bpC bpD
    ring

theorem bp_loss_step (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ) (hy0 : 0≤y) (hy1 : y<1) :
    qLoss (m+1) r (bp l y) y/((m:ℝ)+2)≤qLoss m r (bp l y) y/((m:ℝ)+1) := by
  have M : 0<m := by omega
  rw [show (m:ℝ)+2=(((m+1:ℕ):ℝ)+1) by push_cast;ring,
    bp_step_repr (m+1) r l (by omega) hl y hy0 hy1,bp_step_repr m r l hr hl y hy0 hy1]
  have A:=α_nonneg l
  have B:=α_nonneg (r+1)
  have C:=E_nonneg l
  have D:=E_nonneg (r+1)
  have x0:=bp_nonneg l y hy0
  have H1 : 0≤hinge r (bp l y) y:=le_max_left _ _
  have H2 : 0≤hinge r y (bp l y):=le_max_left _ _
  have Y : 0≤1-y := by linarith
  apply lossAt_step m M
  · unfold bpP;positivity
  · unfold bpE;positivity
  · unfold bpD;positivity
  · unfold bpD bpC
    exact mul_le_mul_of_nonneg_left (by linarith) (bp_posden l y hy0).le
  · unfold bpE bpP
    have eA:=E_le_alpha m l (by omega)
    have eB:=E_le_alpha m (r+1) (by omega)
    have E' := mul_le_mul_of_nonneg_right eB (show 0≤α l*(1-y) by positivity)
    have G:=mul_le_mul_of_nonneg_left (add_le_add eA E') hy0
    nlinarith only [G]

theorem sorted_env_loss_step (m : ℕ) (hm : 2≤m) (x y ka kb : ℝ) (H : feasible x y ka kb)
    (hxy : x≤y) :
    lossEnv (m+1) x y ka kb/((m:ℝ)+2)≤lossSup m/((m:ℝ)+1) := by
  have M : 0<m := by omega
  have m1 : 0<(m:ℝ)+1 := by positivity
  have m2 : 0<(m:ℝ)+2 := by positivity
  have S:=loss_sup_pos m M
  by_cases L : 0≤lossEnv (m+1) x y ka kb
  · obtain ⟨r,hr,Hr⟩:=common_quantile_previous m hm x y ka kb H L
    have x0:=H.1.trans H.2.1
    have y0:=H.2.2.2.1.trans H.2.2.2.2.1
    have y1:=H.2.2.2.2.2.1
    obtain ⟨z,hz,hzL⟩:=endpoint_at_fixed_y (m+1) r x y x0 hxy y1
    have E : lossEnv (m+1) x y ka kb/((m:ℝ)+2)≤qLoss (m+1) r z y/((m:ℝ)+2) :=
      div_le_div_of_nonneg_right (Hr.trans hzL) m2.le
    have step : qLoss (m+1) r z y/((m:ℝ)+2)≤qLoss m r z y/((m:ℝ)+1) := by
      rcases hz with h|⟨l,hl,h⟩
      · rw [h];exact diag_loss_step m r hr y y0 y1
      · rw [h];exact bp_loss_step m r l hr hl y y0 y1
    have bounds:=endpoint_z_bounds r y z y0 hz
    exact E.trans (step.trans (div_le_div_of_nonneg_right (qloss_le_sup m r z y bounds.1 (lt_of_le_of_lt bounds.2 y1) y0 y1) m1.le))
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge L) m2.le).trans (div_nonneg S.le m1.le)

theorem loss_sup_ratio_antitone_from_two (m : ℕ) (hm : 2≤m) :
    lossSup (m+1)/((m:ℝ)+2)≤lossSup m/((m:ℝ)+1) := by
  have m2 : 0<(m:ℝ)+2 := by positivity
  apply (div_le_iff₀ m2).2
  rw [exact_env_sup (m+1)]
  apply csSup_le (envLosses_nonempty (m+1))
  rintro v ⟨x,y,ka,kb,H,rfl⟩
  apply (div_le_iff₀ m2).1
  rcases le_total x y with h|h
  · exact sorted_env_loss_step m hm x y ka kb H h
  · rw [loss_env_symm]
    exact sorted_env_loss_step m hm y x kb ka (feasible_swap x y ka kb H) h

theorem exact_retention_monotone_from_two (m : ℕ) (hm : 2≤m) :
    1-exactScaled m/((m:ℝ)+1)≤1-exactScaled (m+1)/((m:ℝ)+2) := by
  rw [←exactScaled_eq m (by omega),←exactScaled_eq (m+1) (by omega)]
  exact sub_le_sub_left (loss_sup_ratio_antitone_from_two m hm) _

#print axioms diag_loss_step
#print axioms bp_loss_step
#print axioms exact_retention_monotone_from_two
end
end ManySure
