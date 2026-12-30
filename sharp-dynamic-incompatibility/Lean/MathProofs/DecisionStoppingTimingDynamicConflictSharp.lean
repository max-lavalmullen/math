import MathProofs.DecisionStoppingTimingDynamicConflict
namespace DecisionStoppingTiming.DynamicConflict
noncomputable section

def sm : ℝ := Real.sqrt 2-1
def sd : ℝ := sm*(1-sm)/(2*(1+sm))
def sx : ℝ := (sm-sd)/2
def sy : ℝ := sd
def sc : ℝ := sd/(1-sm)

theorem sm_bounds : 0<sm  ∧  sm<1:=by
  unfold sm
  have R:Real.sqrt 2 ^ 2=2:=Real.sq_sqrt (by norm_num)
  have P:=Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem sd_bounds : 0<sd  ∧  sd ≤ sm  ∧  2*sd ≤ 1-sm:=by
  have M:=sm_bounds
  have N:0<1-sm:=by linarith
  have P:0<2*(1+sm):=by linarith [M.1]
  unfold sd
  refine ⟨div_pos (mul_pos M.1 N) P,?_,?_⟩
  · rw [div_le_iff₀ P]
    nlinarith [sq_nonneg sm]
  · have L:sm*(1-sm) ≤ (1-sm)*(1+sm):=by
      have J:=mul_le_mul_of_nonneg_right (show sm ≤ 1+sm by linarith) N.le
      nlinarith only [J]
    have Q:(sm*(1-sm))/(2*(1+sm)) ≤ (1-sm)/2:=by
      apply (div_le_div_iff₀ P (by norm_num:(0:ℝ)<2)).2
      nlinarith only [L]
    linarith

theorem sd_eq : sd/4=(3-2*Real.sqrt 2)/8:=by
  have M:=sm_bounds
  have R:Real.sqrt 2 ^ 2=2:=Real.sq_sqrt (by norm_num)
  unfold sd sm
  have P:Real.sqrt 2≠0:=ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [P]
  nlinarith [Real.sqrt_nonneg 2]

theorem sc_times : sc*(1-sm)=sd:=by
  unfold sc
  field_simp [ne_of_gt (show 0<1-sm by linarith [sm_bounds.2])]

theorem sx_cost : sx/2-sc*sm=sd/4:=by
  have M:=sm_bounds
  have N:1-sm≠0:=ne_of_gt (by linarith [M.2])
  have P:1+sm≠0:=ne_of_gt (by linarith [M.1])
  unfold sx sc sd
  field_simp
  <;> ring

theorem sharp_gap_value : gap sx sy sm sc (1/4) sd=(3-2*Real.sqrt 2)/8:=by
  have M:=sm_bounds
  have D:=sd_bounds
  have C:0 ≤ sc:=div_nonneg D.1.le (by linarith [M.2])
  have CM:=mul_nonneg C M.1.le
  have CN:=mul_nonneg C (show 0 ≤ 1-sm by linarith [M.2])
  have X:=sx_cost
  have Y:=sc_times
  unfold gap
  rw [row_base _ _ _ _ CM,row_base _ _ _ _ CN,row_ge _ _ _ _ _ (by linarith [D.1]) CM]
  have E1:(1-2*(1/4:ℝ))*sx-sc*sm=sd/4:=by linarith
  have E2:(1-2*(1/4:ℝ))*sy-sc*(1-sm) ≤ 0:=by unfold sy;linarith
  have E3:(1-(1/4:ℝ))*sx-(1/4)*(sx+sd)-sc*sm=0:=by linarith
  have E4:row sy (1-sm) sc (1/4) (sy-sd)=0:=by
    unfold row sy
    rw [sub_self,sub_zero,mul_zero,sub_zero,Y]
    norm_num
    linarith [D.1]
  rw [E1,max_eq_right (by linarith [D.1]),max_eq_left E2,E3,max_self,E4]
  linarith [sd_eq]

theorem sharp_parameters :
    0 ≤ sx  ∧  0 ≤ sy  ∧  0<sm  ∧  sm<1  ∧  0 ≤ sc  ∧  0 ≤ sd  ∧ 
    2*sx+sd ≤ sm  ∧  2*sy-sd ≤ 1-sm  ∧  sd ≤ sy:=by
  have M:=sm_bounds
  have D:=sd_bounds
  unfold sx sy sc
  refine ⟨by linarith [D.2.1],D.1.le,M.1,M.2,div_nonneg D.1.le (by linarith [M.2]),D.1.le,by ring_nf;exact le_rfl,by linarith [D.2.2],le_rfl⟩

theorem sharp_zero_offprefix :
    row sx sm sc (1/4) (sx+sd)=0 ∧ row sy (1-sm) sc (1/4) (sy-sd)=0:=by
  have M:=sm_bounds
  have D:=sd_bounds
  have C:0≤sc:=div_nonneg D.1.le (by linarith [M.2])
  have CM:=mul_nonneg C M.1.le
  have Y:=sc_times
  have X:=sx_cost
  constructor
  · rw [row_ge _ _ _ _ _ (by linarith [D.1]) CM]
    rw [show (1-(1/4:ℝ))*sx-(1/4)*(sx+sd)-sc*sm=0 by linarith,max_self]
  · unfold row sy
    rw [sub_self,sub_zero,mul_zero,sub_zero,Y]
    norm_num
    linarith [D.1]

theorem operational_row (a x c h z:ℝ) (C:0≤c*(a+x)):
    max a ((a-z)+max (max z x) ((1-h)*(z+x))-c*(a+x)) - a =
      row x (a+x) c h z:=by
  unfold row
  rcases le_total z x with L|L <;> rcases le_total (max z x) ((1-h)*(z+x)) with U|U
  · rw [max_eq_right L] at U ⊢
    rw [max_eq_right U]
    have A:x-z-c*(a+x)≤(1-h)*x-h*z-c*(a+x):=by nlinarith
    rw [max_eq_right A]
    rcases le_total a ((a-z)+(1-h)*(z+x)-c*(a+x)) with V|V
    · rw [max_eq_right V,max_eq_right (by nlinarith only [V])];ring
    · rw [max_eq_left V,max_eq_left (by nlinarith only [V])];ring
  · rw [max_eq_right L] at U ⊢
    rw [max_eq_left U]
    have A:(1-h)*x-h*z-c*(a+x)≤x-z-c*(a+x):=by nlinarith
    rw [max_eq_left A]
    rcases le_total a ((a-z)+x-c*(a+x)) with V|V
    · rw [max_eq_right V,max_eq_right (by linarith only [V])];ring
    · rw [max_eq_left V,max_eq_left (by linarith only [V])];ring
  · rw [max_eq_left L] at U ⊢
    rw [max_eq_right U]
    have A:x-z-c*(a+x)≤(1-h)*x-h*z-c*(a+x):=by nlinarith
    rw [max_eq_right A]
    rcases le_total a ((a-z)+(1-h)*(z+x)-c*(a+x)) with V|V
    · rw [max_eq_right V,max_eq_right (by nlinarith only [V])];ring
    · rw [max_eq_left V,max_eq_left (by nlinarith only [V])];ring
  · rw [max_eq_left L] at U ⊢
    rw [max_eq_left U]
    have A:x-z-c*(a+x)≤0:=by linarith
    have B:(1-h)*x-h*z-c*(a+x)≤0:=by nlinarith
    rw [max_eq_left (by linarith only [C]:a-z+z-c*(a+x)≤a),max_eq_left (max_le A B)];ring

#print axioms sharp_zero_offprefix
#print axioms operational_row
#print axioms sharp_gap_value
#print axioms sharp_parameters
end
end DecisionStoppingTiming.DynamicConflict
