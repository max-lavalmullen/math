import MathProofs.OrderValueActiveSecondOrder.LowerLimit
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Sqrt
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section

def secondZ (c r:ℝ):ℕ:=⌊c*r⌋₊
def secondA (r:ℝ):ℕ:=⌊r*Real.sqrt r⌋₊
def secondP (r:ℝ):ℝ:=(r⁻¹)^4

theorem real_sqrt_grows : Tendsto Real.sqrt atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((max 0 b)^2)] with r hr
  exact (le_max_right 0 b).trans (Real.le_sqrt_of_sq_le hr)

theorem secondZ_ratio_limit (c:ℝ)(cp:0<c):Tendsto (fun r:ℝ=>(secondZ c r:ℝ)/r) atTop (𝓝 c):=by
  have I:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0):=by simpa only [one_div] using tendsto_inv_atTop_zero
  have L:Tendsto (fun r:ℝ=>c-1/r) atTop (𝓝 c):=by simpa using (tendsto_const_nhds (x:=c)).sub I
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have H:=Nat.lt_floor_add_one (c*r)
    apply (le_div_iff₀ rp).mpr
    have E:(c-1/r)*r=c*r-1:=by field_simp
    rw [E]
    exact le_of_lt (by unfold secondZ;linarith)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    apply (div_le_iff₀ rp).mpr
    exact Nat.floor_le (mul_nonneg cp.le rp.le)

theorem secondA_ratio_limit : Tendsto (fun r:ℝ=>(secondA r:ℝ)/r^2) atTop (𝓝 0):=by
  have I:Tendsto (fun r:ℝ=>1/Real.sqrt r) atTop (𝓝 0):=by simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp real_sqrt_grows)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds I
  · exact Eventually.of_forall (fun r=>div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have sp:0<Real.sqrt r:=Real.sqrt_pos.2 rp
    have E:Real.sqrt r ^ 2=r:=Real.sq_sqrt rp.le
    apply (div_le_div_iff₀ (by positivity) sp).mpr
    have H:=mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg rp.le sp.le) : (secondA r:ℝ)≤r*Real.sqrt r) sp.le
    change (secondA r:ℝ)*Real.sqrt r≤r*Real.sqrt r*Real.sqrt r at H
    have Q:r*Real.sqrt r*Real.sqrt r=r^2:=by calc
      _=r*(Real.sqrt r)^2:=by ring
      _=_:=by rw [E];ring
    rw [Q] at H
    simpa using H

theorem secondA_inverse_limit : Tendsto (fun r:ℝ=>r/((secondA r:ℝ)+1)) atTop (𝓝 0):=by
  have I:Tendsto (fun r:ℝ=>1/Real.sqrt r) atTop (𝓝 0):=by simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp real_sqrt_grows)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds I
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact div_nonneg hr (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    have sp:0<Real.sqrt r:=Real.sqrt_pos.2 rp
    apply (div_le_div_iff₀ (by positivity) sp).mpr
    have H:=Nat.lt_floor_add_one (r*Real.sqrt r)
    change r*Real.sqrt r≤1*((secondA r:ℝ)+1)
    simpa [secondA] using H.le

theorem secondP_limits : Tendsto secondP atTop (𝓝 0) ∧ Tendsto (fun r:ℝ=>secondP r*r) atTop (𝓝 0):=by
  have I:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  refine ⟨?_,?_⟩
  · change Tendsto (fun r:ℝ=>(r⁻¹)^4) atTop (𝓝 0)
    simpa only [zero_pow (by decide : (4:ℕ)≠0)] using I.pow 4
  · have L:Tendsto (fun r:ℝ=>(r⁻¹)^3) atTop (𝓝 0):=by simpa using I.pow 3
    apply L.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    dsimp [secondP];field_simp [rp.ne'];ring

theorem second_parameter_valid (c:ℝ)(cp:0<c):
    ∀ᶠ r:ℝ in atTop, 4≤secondZ c r ∧ (secondZ c r:ℝ)≤r^2 ∧
      (secondA r:ℝ)<r^2 ∧ 0<secondP r ∧ secondP r≤1/2:=by
  have Z:=secondZ_ratio_limit c cp
  have ZA:Tendsto (fun r:ℝ=>(secondZ c r:ℝ)) atTop atTop:=by
    have T:=Z.mul_atTop cp tendsto_id
    apply T.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp
  have A:=secondA_ratio_limit
  have E:=secondP_limits.1
  filter_upwards [(tendsto_atTop.1 ZA 4),Z.eventually_lt_const (show c<c+1 by linarith),A.eventually_lt_const (show (0:ℝ)<1 by norm_num),E.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),eventually_ge_atTop (max 1 (c+1))] with r zL zU aU eU hr
  have rp:0<r:=lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
  refine ⟨by exact_mod_cast zL,?_,?_,by unfold secondP;positivity,eU.le⟩
  · have H: (secondZ c r:ℝ)<(c+1)*r:=(div_lt_iff₀ rp).mp zU
    have I: (c+1)*r≤r*r:=mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hr) rp.le
    nlinarith only [H,I]
  · have J: (secondA r:ℝ)<1*r^2:=(div_lt_iff₀ (by positivity)).mp aU
    simpa using J

#print axioms real_sqrt_grows
#print axioms secondZ_ratio_limit
#print axioms secondA_ratio_limit
#print axioms secondA_inverse_limit
#print axioms secondP_limits
#print axioms second_parameter_valid
end
end HeterogeneousSure
end OrderValue
