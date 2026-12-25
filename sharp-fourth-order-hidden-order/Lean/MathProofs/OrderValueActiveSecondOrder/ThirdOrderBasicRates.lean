import MathProofs.OrderValueActiveSecondOrder.ThirdOrderExactData
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem vanishing_scaled_bound (w f:ℕ → ℝ)(C:ℝ)(hw:Tendsto w atTop atTop)
    (h:∀ᶠ n in atTop,|f n| ≤ C/w n):
    Tendsto f atTop (𝓝 0):=by
  have H:Tendsto (fun n=>C/w n) atTop (𝓝 0):=by
    convert (tendsto_const_nhds (x:=C)).mul (tendsto_inv_atTop_zero.comp hw) using 1 <;> simp [div_eq_mul_inv]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using H.neg) H
  · filter_upwards [h] with n hn
    exact (abs_le.mp hn).1
  · filter_upwards [h] with n hn
    exact (le_abs_self (f n)).trans hn

/-- A nonnegative crossing displacement square divided by the crossing
scale is coercive. Its vanishing forces the unique sharp crossing. -/
theorem crossing_scale_limit (u S:ℕ → ℝ)(b:ℝ)(bp:0<b)(hS:Tendsto S atTop (𝓝 0))
    (h:∀ᶠ n in atTop,0<u n ∧ (u n-b)^2/(2*u n) ≤ S n):
    Tendsto u atTop (𝓝 b):=by
  have bounded:∀ᶠ n in atTop,u n ≤ 2*b+8:=by
    filter_upwards [h,hS.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn sn
    have H:= (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hn.1)).mp hn.2
    by_contra! contra
    have L: u n-b ≥ u n/2:=by linarith
    have I: (u n/2)^2 ≤ (u n-b)^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr L) (show 0 ≤ u n-b+u n/2 by linarith)]
    nlinarith only [H,I,mul_pos (sub_pos.mpr sn) hn.1,mul_pos (show 0<u n-8 by linarith) hn.1]
  have HS:Tendsto (fun n=>(2*(2*b+8))*S n) atTop (𝓝 0):=by simpa using (tendsto_const_nhds.mul hS : Tendsto (fun n=>(2*(2*b+8))*S n) atTop (𝓝 ((2*(2*b+8))*0)))
  have SQ:Tendsto (fun n=>(u n-b)^2) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HS
    · exact Eventually.of_forall (fun n=>sq_nonneg _)
    · filter_upwards [h,bounded] with n hn hb
      have sn:0 ≤ S n:=(div_nonneg (sq_nonneg (u n-b)) (mul_nonneg (by norm_num : (0:ℝ)≤2) hn.1.le)).trans hn.2
      have H:=(div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hn.1)).mp hn.2
      nlinarith only [H,mul_le_mul_of_nonneg_right hb sn]
  have E:Tendsto (fun n=>Real.sqrt ((u n-b)^2)) atTop (𝓝 0):=by simpa using SQ.sqrt
  simp only [Real.sqrt_sq_eq_abs] at E
  have V:Tendsto (fun n=>u n-b) atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using E)
  convert V.add (tendsto_const_nhds (x:=b)) using 1 <;> simp

#print axioms vanishing_scaled_bound
#print axioms crossing_scale_limit
end
end HeterogeneousSure
end OrderValue
