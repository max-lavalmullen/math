import MathProofs.OrderValueManySureSecondOrder.ManySureSecondOrderLimits
namespace ManySure
open Filter Topology
noncomputable section

def trialL (m : ℕ) := ⌊Real.sqrt 2*scale m⌋₊
def trialR (m : ℕ) := ⌊Real.sqrt (2+c)*scale m⌋₊
theorem trialL_lt_trialR (m : ℕ) : trialL m≤trialR m := by
  unfold trialL trialR
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [c_properties.1])) (Real.sqrt_nonneg _)

theorem trialR_eventually : ∀ᶠ m in atTop, trialR m<m := by
  have P:0<Real.sqrt (2+c):=Real.sqrt_pos.2 (by linarith [c_properties.1])
  filter_upwards [(tendsto_atTop.1 scale_atTop) (Real.sqrt (2+c)+1)] with m h
  have S:=scale_sq m
  have s0:0<scale m:=by linarith
  have G:Real.sqrt (2+c)*scale m<(m:ℝ):=by
    have H:=mul_lt_mul_of_pos_right (show Real.sqrt (2+c)<scale m by linarith) s0
    nlinarith only [H,S]
  have F:=Nat.floor_le (show 0≤Real.sqrt (2+c)*scale m by positivity)
  exact_mod_cast F.trans_lt G

theorem floor_index_limit (a : ℝ) (ha : 0≤a) (k : ℕ) :
    Tendsto (fun m=>Lindex m (⌊a*scale m⌋₊+k)) atTop (𝓝 a) := by
  have Q:= (tendsto_nat_floor_mul_div_atTop ha).comp scale_atTop
  have J: Tendsto (fun m:ℕ=>((k:ℝ)+1)*(scale m)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul inv_scale_limit :
      Tendsto (fun m:ℕ=>((k:ℝ)+1)*(scale m)⁻¹) atTop (𝓝 (((k:ℝ)+1)*0)))
  have S:=Q.add J
  rw [add_zero] at S
  apply S.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  have P:=scale_pos m (by omega)
  unfold Lindex
  push_cast
  field_simp [P.ne']
  <;> ring

theorem alpha_index_limit (j : ℕ→ℕ) (a : ℝ) (ha : 0<a)
    (H : Tendsto (fun m=>Lindex m (j m)) atTop (𝓝 a)) :
    Tendsto (fun m=>α (j m)) atTop (𝓝 1) := by
  have J:=inv_scale_limit.div H ha.ne'
  rw [zero_div] at J
  have L : Tendsto (fun m=>1-α (j m)) atTop (𝓝 0) := by
    apply J.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    rw [α_complement]
    unfold Lindex
    have P:=scale_pos m (by omega)
    field_simp [P.ne',show (j m:ℝ)+1≠0 by positivity]
  have K : Tendsto (fun m=>1-(1-α (j m))) atTop (𝓝 (1-0)) :=
    tendsto_const_nhds.sub L
  simpa using K

theorem trialL_index_limit : Tendsto (fun m=>Lindex m (trialL m)) atTop (𝓝 (Real.sqrt 2)) := by
  simpa [trialL] using floor_index_limit (Real.sqrt 2) (Real.sqrt_nonneg _) 0
theorem trialR_index_limit : Tendsto (fun m=>Lindex m (trialR m+1)) atTop (𝓝 (Real.sqrt (2+c))) := by
  simpa [trialR] using floor_index_limit (Real.sqrt (2+c)) (Real.sqrt_nonneg _) 1

theorem trial_gap_limit :
    Tendsto (fun m=>scale m*(c-(bpQ m (trialR m) (trialL m)).val ys)) atTop (𝓝 secondG) := by
  have L:=trialL_index_limit
  have R:=trialR_index_limit
  have LP : 0<Real.sqrt 2 := by positivity
  have RP : 0<Real.sqrt (2+c) := Real.sqrt_pos.2 (by linarith [c_properties.1])
  have B:=alpha_index_limit trialL _ LP L
  have A:=alpha_index_limit (fun m=>trialR m+1) _ RP R
  let f (z : ℝ×ℝ×ℝ×ℝ) :=
    A0 ys/z.2.2.1+z.1*ys*z.2.2.1/2+z.1*C0 ys/z.2.2.2+
    z.1*z.2.1*ys*(1-ys)*z.2.2.2/2
  have F : ContinuousAt f (1,1,Real.sqrt 2,Real.sqrt (2+c)) := by
    unfold f
    fun_prop (disch := first | exact LP.ne' | exact RP.ne')
  have T:=F.tendsto.comp (B.prodMk_nhds (A.prodMk_nhds (L.prodMk_nhds R)))
  have N:=normD_limit trialR trialL (fun _=>ys) tendsto_const_nhds B A
  have G:=remG_limit trialR trialL (fun _=>ys) tendsto_const_nhds B A
  have P:=D0_pos ys ys_bounds.1.le
  have K:=(T.add G).div N P.ne'
  have E : (f (1,1,Real.sqrt 2,Real.sqrt (2+c))+0)/D0 ys=secondG := by
    rw [add_zero,←psi_min_attains]
    unfold f psi D0 A0 C0
    ring
  rw [E] at K
  apply K.congr'
  filter_upwards [trialR_eventually] with m hr
  rw [←ys_limiting,scaled_value_gap m (trialR m) (trialL m) hr (by have :=trialL_lt_trialR m;omega) ys ys_bounds.1.le]
  rfl

theorem trial_candidate_le (m r l : ℕ) (hr : r<m) (hl : l≤r+1) (y : ℝ) (hy0 : 0≤y) (hy1 : y≤1) :
    (bpQ m r l).val y≤exactScaled m := by
  rw [←exactScaled_eq m (by omega)]
  exact ((bpQ m r l).best_dominates (bpQ_valid m r l hr hl) y hy0 hy1).trans
    (bp_best_le_sup m r l hr hl)

theorem second_order_limit : Tendsto (fun m=>scale m*(c-exactScaled m)) atTop (𝓝 secondG) := by
  apply tendsto_order.2
  constructor
  · exact second_order_liminf
  · intro v hv
    filter_upwards [(tendsto_order.1 trial_gap_limit).2 v hv,trialR_eventually] with m H hr
    apply lt_of_le_of_lt _ H
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (trial_candidate_le m (trialR m) (trialL m)
      hr (by have :=trialL_lt_trialR m;omega) ys ys_bounds.1.le ys_bounds.2.le) c) (Real.sqrt_nonneg _)

theorem second_order_integrable : Tendsto
    (fun m : ℕ=>Real.sqrt (m:ℝ)*(c-sSup (integralLosses m))) atTop (𝓝 secondG) := by
  apply second_order_limit.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  rw [exact_integrable_scaled_loss m (by omega)]
  rfl

#print axioms trial_gap_limit
#print axioms second_order_limit
#print axioms second_order_integrable
end
end ManySure
