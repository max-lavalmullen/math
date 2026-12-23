import MathProofs.OrderValueManySureSecondOrder.ManySureSecondOrderGap
namespace ManySure
open Filter Topology Finset
noncomputable section

theorem exactScaled_limit : Tendsto exactScaled atTop (𝓝 c) := by
  apply lossSup_limit.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  exact exactScaled_eq m (by omega)

theorem exactScaled_upper (m : ℕ) (hm : 0<m) : exactScaled m≤c := by
  rw [←exactScaled_eq m hm];exact sup_upper m

theorem exact_max_bp (m : ℕ) (hm : 0<m) (hc : (31/100:ℝ)<exactScaled m) :
    ∃ r l : ℕ, r<m ∧ l≤r+1 ∧ ∃ y : ℝ, 0≤y ∧ y≤1 ∧
       (bpQ m r l).val y=exactScaled m := by
  classical
  have E : exactScaled m∈candidates m := by
    unfold exactScaled
    rw [dif_pos hm]
    exact max'_mem _ _
  unfold candidates at E
  obtain ⟨r,hr,E⟩:=mem_biUnion.mp E
  have hr':r<m:=mem_range.mp hr
  rcases mem_insert.mp E with h|h
  · have H:=(diagQ m r).arg_properties (diagQ_valid m r hr')
    have K:=diagonal_below_point31 m r hr' _ H.1 H.2.1
    change (diagQ m r).best≤_ at K
    rw [h] at hc
    exact False.elim (not_lt_of_ge K hc)
  · obtain ⟨l,hl,E⟩:=mem_image.mp h
    have hl':l≤r+1:=by have :=mem_range.mp hl;omega
    have H:=(bpQ m r l).arg_properties (bpQ_valid m r l hr' hl')
    exact ⟨r,l,hr',hl',(bpQ m r l).arg,H.1,H.2.1,E⟩

theorem eventual_bp_choice :
    ∃ r l : ℕ→ℕ, ∃ y : ℕ→ℝ, ∀ᶠ m in atTop,
     r m<m ∧ l m≤r m+1 ∧ 0≤y m ∧ y m≤1 ∧
     (bpQ m (r m) (l m)).val (y m)=exactScaled m := by
  classical
  have Ev := (tendsto_order.1 exactScaled_limit).1 _ c_properties.2.1
  let p (m : ℕ) := ∃ r l : ℕ, r<m ∧ l≤r+1 ∧ ∃ y : ℝ, 0≤y ∧ y≤1 ∧
    (bpQ m r l).val y=exactScaled m
  have E : ∀ᶠ m in atTop, p m := by
    filter_upwards [Ev,eventually_ge_atTop (1:ℕ)] with m H hm
    exact exact_max_bp m (by omega) H
  let r (m : ℕ) := if h:p m then Classical.choose h else 0
  let l (m : ℕ) := if h:p m then Classical.choose (Classical.choose_spec h) else 0
  let y (m : ℕ) := if h:p m then Classical.choose (Classical.choose_spec (Classical.choose_spec h)).2.2 else 0
  refine ⟨r,l,y,?_⟩
  filter_upwards [E] with m H
  simp only [r,l,y,dif_pos H]
  have C:=Classical.choose_spec (Classical.choose_spec H)
  exact ⟨C.1,C.2.1,(Classical.choose_spec C.2.2).1,(Classical.choose_spec C.2.2).2.1,
    (Classical.choose_spec C.2.2).2.2⟩

theorem D0_pos (y : ℝ) (hy : 0≤y) : 0<D0 y := by unfold D0;positivity
theorem D0_le (y : ℝ) (hy : 0≤y) (hy' : y≤1) : D0 y≤9/2 := by
  have h : y^2≤1:=by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')]
  unfold D0;linarith

theorem limiting_le_one (b y : ℝ) (hb : 0≤b) (hb1 : b≤1) (hy : 0≤y) (hy1 : y≤1) :
    limiting b y≤limiting 1 y := by
  have H:=limiting_increment b y hb hb1 hy hy1
  have B : 0≤1-b := by linarith
  have Y : 0≤2-y := by linarith
  have D:=limiting_denom_pos b y hb hy
  have D':=D0_pos y hy
  change limiting 1 y-limiting b y=(1-b)*y*(2-y)*(1+y)/(D0 y*(1+(1+b)*y+(3/2:ℝ)*b*y^2)) at H
  have P : 0≤(1-b)*y*(2-y)*(1+y)/(D0 y*(1+(1+b)*y+(3/2:ℝ)*b*y^2)) := by positivity
  linarith

theorem limit_one_le_c (y : ℝ) (hy : 0≤y) : limiting 1 y≤c := by
  have H:=limit_one_exact_gap y hy
  have h : 0≤3*c+2 := by linarith [c_properties.1]
  have P:=D0_pos y hy
  change c-limiting 1 y=(3*c+2)/2*(y-ys)^2/D0 y at H
  have J : 0≤(3*c+2)/2*(y-ys)^2/D0 y := by positivity
  linarith

theorem maximizer_y_sq_bound (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ)
    (hy0 : 0≤y) (hy1 : y≤1) (hv : (bpQ m r l).val y=exactScaled m) :
    (y-ys)^2≤(9/(3*c+2))*(c-exactScaled m) := by
  have H:=breakpoint_limiting_upper m r l hr hl y hy0 hy1
  rw [hv] at H
  have J:=limiting_le_one (α l) y (α_nonneg _) (α_le_one _) hy0 hy1
  have E:=limit_one_exact_gap y hy0
  change c-limiting 1 y=(3*c+2)/2*(y-ys)^2/D0 y at E
  have D:=D0_pos y hy0
  have C : 0<3*c+2 := by linarith [c_properties.1]
  have G : 0≤c-exactScaled m:=by linarith [limit_one_le_c y hy0]
  have P : (3*c+2)/2*(y-ys)^2≤(c-exactScaled m)*D0 y := by
    apply (div_le_iff₀ D).1
    rw [←E];linarith
  have K:=mul_le_mul_of_nonneg_left (D0_le y hy0 hy1) G
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ C).2
  nlinarith only [P,K]

theorem maximizer_y_limit (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (H : ∀ᶠ m in atTop, r m<m ∧ l m≤r m+1 ∧ 0≤y m ∧ y m≤1 ∧
     (bpQ m (r m) (l m)).val (y m)=exactScaled m) :
    Tendsto y atTop (𝓝 ys) := by
  have U : Tendsto (fun m=>9/(3*c+2)*(c-exactScaled m)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.sub exactScaled_limit) :
      Tendsto (fun m=>9/(3*c+2)*(c-exactScaled m)) atTop (𝓝 (9/(3*c+2)*(c-c))))
  have S : Tendsto (fun m=>(y m-ys)^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
      (Eventually.of_forall (fun _=>sq_nonneg _))
      (H.mono (fun m h=>maximizer_y_sq_bound m _ _ h.1 h.2.1 _ h.2.2.1 h.2.2.2.1 h.2.2.2.2))
  have J : Tendsto (fun m=>|y m-ys|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] using S.sqrt
  rw [Metric.tendsto_nhds]
  intro ε he
  have E: ∀ᶠ m in atTop, |y m-ys|<ε := (tendsto_order.1 J).2 ε he
  simpa only [Real.dist_eq] using E

theorem increment_bound (b y : ℝ) (hb : 0≤b) (hb1 : b≤1) (hy : 0≤y) (hy1 : y≤1) :
    (1-b)*y*(2-y)*(1+y)≤(81/4)*(limiting 1 y-limiting b y) := by
  have D:=D0_pos y hy
  have E:=limiting_denom_pos b y hb hy
  have E' : 1+(1+b)*y+(3/2:ℝ)*b*y^2≤D0 y := by
    have h : 0≤(1-b)*y := mul_nonneg (by linarith) hy
    have j : 0≤(1-b)*y^2 := mul_nonneg (by linarith) (sq_nonneg _)
    unfold D0; nlinarith only [h,j]
  have G:=mul_le_mul_of_nonneg_left (E'.trans (D0_le y hy hy1)) D.le
  have K:=mul_le_mul_of_nonneg_right (D0_le y hy hy1) (show (0:ℝ)≤9/2 by norm_num)
  have L : D0 y*(1+(1+b)*y+(3/2:ℝ)*b*y^2)≤81/4 := by linarith only [G,K]
  have J:=limiting_increment b y hb hb1 hy hy1
  change limiting 1 y-limiting b y=(1-b)*y*(2-y)*(1+y)/(D0 y*(1+(1+b)*y+(3/2:ℝ)*b*y^2)) at J
  have P:=limiting_le_one b y hb hb1 hy hy1
  have I := mul_le_mul_of_nonneg_left L (sub_nonneg.mpr P)
  have M := (eq_div_iff (mul_pos D E).ne').1 J
  nlinarith only [I,M]

theorem maximizer_alpha_limit (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (H : ∀ᶠ m in atTop, r m<m ∧ l m≤r m+1 ∧ 0≤y m ∧ y m≤1 ∧
     (bpQ m (r m) (l m)).val (y m)=exactScaled m) :
    Tendsto (fun m=>α (l m)) atTop (𝓝 1) ∧ Tendsto (fun m=>α (r m+1)) atTop (𝓝 1) := by
  have Y:=maximizer_y_limit r l y H
  have U : Tendsto (fun m=>(81/4:ℝ)*(c-exactScaled m)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.sub exactScaled_limit) :
      Tendsto (fun m=>(81/4:ℝ)*(c-exactScaled m)) atTop (𝓝 ((81/4:ℝ)*(c-c))))
  have B : Tendsto (fun m=>(1-α (l m))*y m*(2-y m)*(1+y m)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
    · filter_upwards [H] with m h
      have A : 0≤1-α (l m):=by linarith [α_le_one (l m)]
      have y0:=h.2.2.1
      have y1:=h.2.2.2.1
      have J : 0≤2-y m := by linarith
      positivity
    · filter_upwards [H] with m h
      have K:=increment_bound (α (l m)) (y m) (α_nonneg _) (α_le_one _) h.2.2.1 h.2.2.2.1
      have L:=breakpoint_limiting_upper m (r m) (l m) h.1 h.2.1 (y m) h.2.2.1 h.2.2.2.1
      rw [h.2.2.2.2] at L
      have P:=limit_one_le_c (y m) h.2.2.1
      linarith only [K,L,P]
  have T : Tendsto (fun m=>y m*(2-y m)*(1+y m)) atTop (𝓝 (ys*(2-ys)*(1+ys))) :=
    (Y.mul (tendsto_const_nhds.sub Y)).mul (tendsto_const_nhds.add Y)
  have P : 0<ys*(2-ys)*(1+ys) := by
    have Y0:=ys_bounds.1
    have Y1 : 0<2-ys:=by linarith [ys_bounds.2]
    positivity
  have Q : Tendsto (fun m=>1-α (l m)) atTop (𝓝 0) := by
    have J:=B.div T P.ne'
    rw [zero_div] at J
    apply J.congr'
    filter_upwards [(tendsto_order.1 T).1 0 P] with m h
    field_simp [h.ne']
    <;> ring
  have L : Tendsto (fun m=>α (l m)) atTop (𝓝 1) := by
    have J : Tendsto (fun m=>1-(1-α (l m))) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub Q
    simpa using J
  refine ⟨L,?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds
    (H.mono (fun m h=>α_mono h.2.1)) (Eventually.of_forall (fun m=>α_le_one _))

#print axioms eventual_bp_choice
#print axioms maximizer_y_limit
#print axioms maximizer_alpha_limit
end
end ManySure
