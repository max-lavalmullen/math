import MathProofs.OrderValueActiveSecondOrder.FourthOrderPopulationThreshold
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- The natural mesoscopic rank floor(m^(1/4)) has unit rescaled rank. -/
theorem fourth_mesoscopic_floor (m:ℕ→ℕ)(M:Tendsto m atTop atTop):
    Tendsto (fun n=>(⌊fourthW (m n)⌋₊:ℝ)*fourthU (m n)) atTop (𝓝 1):=by
  have U:=fourthU_limit.comp M
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n=>1-fourthU (m n)) atTop (𝓝 1) by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub U)
    tendsto_const_nhds
  · filter_upwards [M.eventually_gt_atTop 0] with n H
    have wp:=fourthW_pos (m n) H
    have I:=mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (fourthW (m n))) (inv_pos.mpr wp)
    rw [mul_inv_cancel₀ wp.ne',add_mul,one_mul] at I
    unfold fourthU
    linarith
  · filter_upwards [M.eventually_gt_atTop 0] with n H
    have wp:=fourthW_pos (m n) H
    have I:=mul_le_mul_of_nonneg_right (Nat.floor_le wp.le) (inv_nonneg.mpr wp.le)
    rw [mul_inv_cancel₀ wp.ne'] at I
    exact I

/-- At every finite mesoscopic scaled rank the collision error of
replacement sampling tends to zero, regardless of the actual layers. -/
theorem fourth_mesoscopic_error (m r:ℕ→ℕ)(x:ℝ)(M:Tendsto m atTop atTop)
    (R:Tendsto (fun n=>(r n:ℝ)*fourthU (m n)) atTop (𝓝 x)):
    (∀ᶠ n in atTop,r n<m n) ∧
    Tendsto (fun n=>(r n:ℝ)^2/((m n:ℝ)-(r n:ℝ))) atTop (𝓝 0):=by
  let u n:=fourthU (m n)
  have U:=fourthU_limit.comp M
  have P:Tendsto (fun n=>(r n:ℝ)/m n) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>((r n:ℝ)*u n)*(u n)^3) atTop (𝓝 0) by simpa [u] using R.mul (U.pow 3)).congr'
    filter_upwards [M.eventually_gt_atTop 0] with n H
    have wp:=fourthW_pos (m n) H
    have E:=fourthW_pow (m n)
    dsimp [u,fourthU]
    rw [←E]
    field_simp [wp.ne'] <;> ring <;> simp
  have S:Tendsto (fun n=>(r n:ℝ)^2/m n) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>((r n:ℝ)*u n)^2*(u n)^2) atTop (𝓝 0) by simpa [u] using (R.pow 2).mul (U.pow 2)).congr'
    filter_upwards [M.eventually_gt_atTop 0] with n H
    have wp:=fourthW_pos (m n) H
    have E:=fourthW_pow (m n)
    dsimp [u,fourthU]
    rw [←E]
    field_simp [wp.ne'] <;> ring <;> simp
  have rm:∀ᶠ n in atTop,r n<m n:=by
    filter_upwards [M.eventually_gt_atTop 0,P.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n H I
    have mp:0<(m n:ℝ):=by exact_mod_cast H
    have J: (r n:ℝ)<m n:=(div_lt_one mp).mp I
    exact_mod_cast J
  refine ⟨rm,?_⟩
  have D:Tendsto (fun n=>1-(r n:ℝ)/m n) atTop (𝓝 1):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub P
  apply (show Tendsto (fun n=>((r n:ℝ)^2/m n)/(1-(r n:ℝ)/m n)) atTop (𝓝 0) by simpa using S.div D one_ne_zero).congr'
  filter_upwards [M.eventually_gt_atTop 0,rm] with n H Rm
  have mp:0<(m n:ℝ):=by exact_mod_cast H
  have d:0<(m n:ℝ)-(r n:ℝ):=sub_pos.mpr (by exact_mod_cast Rm)
  have v:0<1-(r n:ℝ)/m n:=sub_pos.mpr ((div_lt_one mp).mpr (by exact_mod_cast Rm))
  field_simp [mp.ne',d.ne',v.ne'] <;> ring

#print axioms fourth_mesoscopic_floor
#print axioms fourth_mesoscopic_error
end
end HeterogeneousSure
end OrderValue
