import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def fourthT (b s w:ℝ):ℕ:=⌊b*w^2+s*w⌋₊
def fourthV (b s w:ℝ):ℝ:=(fourthT b s w:ℝ)/w^2

theorem fourth_shift_limit (b s:ℝ)(bp:0<b)(s0:0≤s):
    Tendsto (fun w:ℝ=>(fourthV b s w-b)/w⁻¹) atTop (𝓝 s):=by
  have I:Tendsto (fun w:ℝ=>1/w) atTop (𝓝 0):=by simpa only [one_div] using tendsto_inv_atTop_zero
  have L:Tendsto (fun w:ℝ=>s-1/w) atTop (𝓝 s):=by simpa using (tendsto_const_nhds (x:=s)).sub I
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with w wp
    have H:=Nat.lt_floor_add_one (b*w^2+s*w)
    have E:(fourthV b s w-b)/w⁻¹=((fourthT b s w:ℝ)-b*w^2)/w:=by unfold fourthV;field_simp [wp.ne'];ring
    rw [E]
    apply (le_div_iff₀ wp).mpr
    rw [show (s-1/w)*w=s*w-1 by field_simp [wp.ne']]
    unfold fourthT
    linarith only [H]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with w wp
    have H:=Nat.floor_le (show 0≤b*w^2+s*w by positivity)
    rw [show (fourthV b s w-b)/w⁻¹=((fourthT b s w:ℝ)-b*w^2)/w by unfold fourthV;field_simp [wp.ne'];ring]
    apply (div_le_iff₀ wp).mpr
    unfold fourthT
    linarith only [H]

theorem fourth_V_limit (b s:ℝ)(bp:0<b)(s0:0≤s):
    Tendsto (fourthV b s) atTop (𝓝 b):=by
  have I:Tendsto (fun w:ℝ=>w⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have H:=((fourth_shift_limit b s bp s0).mul I).add (tendsto_const_nhds (x:=b))
  apply (show Tendsto (fun w:ℝ=>(fourthV b s w-b)/w⁻¹*w⁻¹+b) atTop (𝓝 b) by simpa using H).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w wp
  field_simp [wp.ne']

theorem fourth_high_count_quadratic_limit (α:ℝ)(ap:0<α):
    Tendsto (fun w:ℝ=>(refinedQ α w-α)^2/w⁻¹) atTop (𝓝 0):=by
  have I:Tendsto (fun w:ℝ=>w⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have J:Tendsto (fun w:ℝ=>w⁻¹^5) atTop (𝓝 0):=by simpa using I.pow 5
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds J
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with w wp
    positivity
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with w wp
    have lo:=Nat.lt_floor_add_one (α*w^3)
    have hi:=Nat.floor_le (show 0≤α*w^3 by positivity)
    have E:refinedQ α w-α=((refinedA α w:ℝ)-α*w^3)/w^3:=by unfold refinedQ;field_simp [wp.ne'] <;> ring
    rw [E]
    let x:ℝ:=(refinedA α w:ℝ)-α*w^3
    have x0:x≤0:=by dsimp [x,refinedA,secondZ];linarith only [hi]
    have x1:-1≤x:=by dsimp [x,refinedA,secondZ];linarith only [lo]
    have Q:x^2≤1:=by nlinarith only [mul_nonneg (show 0≤1+x by linarith) (show 0≤1-x by linarith)]
    change (x/w^3)^2/w⁻¹≤w⁻¹^5
    rw [show (x/w^3)^2/w⁻¹=x^2*w⁻¹^5 by field_simp [wp.ne'];ring]
    exact (mul_le_mul_of_nonneg_right Q (by positivity)).trans_eq (one_mul _)

#print axioms fourth_shift_limit
#print axioms fourth_V_limit
#print axioms fourth_high_count_quadratic_limit
end
end HeterogeneousSure
end OrderValue
