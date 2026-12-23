import MathProofs.OrderValueManySureSecondOrder.ManySureSecondOrderMax
namespace ManySure
open Filter Topology
noncomputable section

theorem scale_atTop : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [((tendsto_atTop.1 (tendsto_natCast_atTop_atTop :
    Tendsto (fun m:ℕ=>(m:ℝ)) atTop atTop)) (b^2))] with m h
  have P:=Real.sqrt_nonneg (m:ℝ)
  have S:=scale_sq m
  change b≤scale m
  by_contra! H
  have J : 0<scale m+b := by unfold scale at H ⊢;linarith
  have K:=mul_pos (sub_pos.mpr H) J
  nlinarith only [K,S,h]

theorem inv_scale_limit : Tendsto (fun m=>(scale m)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp scale_atTop

theorem inv_m_limit : Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem cont_limiting_one : ContinuousAt (limiting 1) ys := by
  have P:=D0_pos ys ys_bounds.1.le
  unfold limiting
  fun_prop (disch := norm_num;change D0 ys≠0;exact P.ne')

theorem cont_A0 : ContinuousAt A0 ys := by
  unfold A0
  have H : ContinuousAt (fun y : ℝ=>limiting 1 y) ys := cont_limiting_one
  fun_prop

theorem cont_C0 : ContinuousAt C0 ys := by
  unfold C0
  have H : ContinuousAt (fun y : ℝ=>limiting 1 y) ys := cont_limiting_one
  fun_prop (disch := norm_num)

theorem A0_ys : A0 ys=ys := by unfold A0;rw [ys_limiting,ys_identity];ring

theorem C0_ys : C0 ys=ys*(1-ys)*(1+c/2) := by unfold C0;rw [ys_limiting]

theorem normD_expr (m r l : ℕ) (hm : 0<m) (y : ℝ) :
    normD m r l y =
     D0 y-(1-α l)*y*(1+(3/2:ℝ)*y)+α l*(1-α (r+1))*y*(1-y)/2+
      remD (α l) y*(m:ℝ)⁻¹ := by
  unfold normD
  rw [bp_qd_exact]
  have M : (m:ℝ)≠0:=by positivity
  field_simp [M]
  <;> ring

theorem normD_limit (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (Y : Tendsto y atTop (𝓝 ys))
    (B : Tendsto (fun m=>α (l m)) atTop (𝓝 1))
    (A : Tendsto (fun m=>α (r m+1)) atTop (𝓝 1)) :
    Tendsto (fun m=>normD m (r m) (l m) (y m)) atTop (𝓝 (D0 ys)) := by
  let f (z : ℝ×ℝ×ℝ×ℝ) :=
    D0 z.2.2.1-(1-z.1)*z.2.2.1*(1+(3/2:ℝ)*z.2.2.1)+
      z.1*(1-z.2.1)*z.2.2.1*(1-z.2.2.1)/2+remD z.1 z.2.2.1*z.2.2.2
  have C : Continuous f := by unfold f D0 remD;fun_prop
  have T:=C.continuousAt.tendsto.comp (B.prodMk_nhds (A.prodMk_nhds (Y.prodMk_nhds inv_m_limit)))
  have V:f (1,1,ys,0)=D0 ys:=by simp [f]
  rw [V] at T
  apply T.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  exact (normD_expr m _ _ (by omega) _).symm

theorem remG_limit (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (Y : Tendsto y atTop (𝓝 ys))
    (B : Tendsto (fun m=>α (l m)) atTop (𝓝 1))
    (A : Tendsto (fun m=>α (r m+1)) atTop (𝓝 1)) :
    Tendsto (fun m=>remG (α (r m+1)) (α (l m)) (y m)/scale m) atTop (𝓝 0) := by
  let f (z : ℝ×ℝ×ℝ) := remG z.1 z.2.1 z.2.2
  have C : ContinuousAt f (1,1,ys) := by
    unfold f remG remD
    have P : ContinuousAt (fun z : ℝ×ℝ×ℝ=>z.2.2) (1,1,ys) := by fun_prop
    have H : ContinuousAt (fun z : ℝ×ℝ×ℝ=>limiting 1 z.2.2) (1,1,ys) := cont_limiting_one.comp (f := fun z : ℝ×ℝ×ℝ=>z.2.2) (x := (1,1,ys)) P
    fun_prop
  have T:=C.tendsto.comp (A.prodMk_nhds (B.prodMk_nhds Y))
  have J:=T.mul inv_scale_limit
  simpa [f,div_eq_mul_inv] using J

theorem lowerCorrection_ys : lowerCorrection 1 1 ys=secondG*D0 ys := by
  have P:=D0_pos ys ys_bounds.1.le
  have Y0:=ys_bounds.1.le
  have Y1 : 0≤1-ys := by linarith [ys_bounds.2]
  have H : 0≤2+c:=by linarith [c_properties.1]
  unfold lowerCorrection secondG
  rw [A0_ys,C0_ys]
  change _ = (ys*(Real.sqrt 2+(1-ys)*Real.sqrt (2+c))/D0 ys)*D0 ys
  rw [div_mul_cancel₀ _ P.ne']
  have J : ys*(1*ys/2)=(ys/2)^2*2 := by ring
  have K : 1*(ys*(1-ys)*(1+c/2))*(1*1*ys*(1-ys)/2) =
      (ys*(1-ys)/2)^2*(2+c) := by ring
  rw [J,K,Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0≤ys/2),Real.sqrt_sq (by positivity : 0≤ys*(1-ys)/2)]
  ring

theorem lowerCorrection_limit (r l : ℕ→ℕ) (y : ℕ→ℝ)
    (Y : Tendsto y atTop (𝓝 ys))
    (B : Tendsto (fun m=>α (l m)) atTop (𝓝 1))
    (A : Tendsto (fun m=>α (r m+1)) atTop (𝓝 1)) :
    Tendsto (fun m=>lowerCorrection (α (r m+1)) (α (l m)) (y m)) atTop
      (𝓝 (secondG*D0 ys)) := by
  let f (z : ℝ×ℝ×ℝ) := lowerCorrection z.1 z.2.1 z.2.2
  have C : ContinuousAt f (1,1,ys) := by
    unfold f lowerCorrection
    have P : ContinuousAt (fun z : ℝ×ℝ×ℝ=>z.2.2) (1,1,ys) := by fun_prop
    have HA : ContinuousAt (fun z : ℝ×ℝ×ℝ=>A0 z.2.2) (1,1,ys) := cont_A0.comp (f := fun z : ℝ×ℝ×ℝ=>z.2.2) (x := (1,1,ys)) P
    have HC : ContinuousAt (fun z : ℝ×ℝ×ℝ=>C0 z.2.2) (1,1,ys) := cont_C0.comp (f := fun z : ℝ×ℝ×ℝ=>z.2.2) (x := (1,1,ys)) P
    fun_prop (disch := norm_num)
  simpa [f,lowerCorrection_ys] using C.tendsto.comp (A.prodMk_nhds (B.prodMk_nhds Y))

theorem second_order_liminf (v : ℝ) (hv : v<secondG) :
    ∀ᶠ m in atTop, v<scale m*(c-exactScaled m) := by
  obtain ⟨r,l,y,H⟩:=eventual_bp_choice
  have Y:=maximizer_y_limit r l y H
  obtain ⟨B,A⟩:=maximizer_alpha_limit r l y H
  have N:=normD_limit r l y Y B A
  have R:=remG_limit r l y Y B A
  have L:=lowerCorrection_limit r l y Y B A
  have P:=D0_pos ys ys_bounds.1.le
  have T:= (L.add R).div N P.ne'
  rw [add_zero,mul_div_cancel_right₀ _ P.ne'] at T
  have ap:=cont_A0.tendsto.comp Y
  rw [A0_ys] at ap
  filter_upwards [(tendsto_order.1 T).1 v hv,H,(tendsto_order.1 ap).1 0 ys_bounds.1] with m J h ha
  have K:=correction_lower m (r m) (l m) h.1 h.2.1 (y m) h.2.2.1 h.2.2.2.1 ha.le
  rw [h.2.2.2.2] at K
  have G:=limit_one_le_c (y m) h.2.2.1
  apply J.trans_le
  apply K.trans
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right G _) (Real.sqrt_nonneg _)

#print axioms second_order_liminf
end
end ManySure
