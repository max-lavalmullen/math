import MathProofs.CorrelationGapBlockThreeLimit
namespace MathProofs.CorrelationGapBlock
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem threeOpt_tendsto:
    Tendsto threeOpt atTop (𝓝 (19/27)):=by
  have I:Tendsto (fun l:ℕ=>(l:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H:=threeOpt_sharp_limit.mul I
  have H':Tendsto (fun l:ℕ=>threeOpt l-19/27) atTop (𝓝 0):=by
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with l hl
    have L:(l:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hl)
    field_simp [L] <;> ring
  have C:Tendsto (fun _:ℕ=>(19/27:ℝ)) atTop (𝓝 (19/27)):=tendsto_const_nhds
  convert H'.add C using 1
  · funext l;ring
  · ring

theorem threeCorrelationRatio_limit:
    Tendsto (fun l:ℕ=>(l:ℝ)*(27/19-1/threeOpt l)) atTop (𝓝 (147/722)):=by
  have C:Tendsto (fun _:ℕ=>(19/27:ℝ)) atTop (𝓝 (19/27)):=tendsto_const_nhds
  have D:=C.mul threeOpt_tendsto
  have H:=threeOpt_sharp_limit.div D (by norm_num)
  have V:Tendsto (fun l:ℕ=>(l:ℝ)*(threeOpt l-19/27)/((19/27)*threeOpt l)) atTop (𝓝 (147/722)):=by
    convert H using 1 <;> norm_num
  apply V.congr'
  have E:∀ᶠ l in atTop,threeOpt l>0:=(threeOpt_tendsto.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<19/27)))
  filter_upwards [E] with l hl
  have N:threeOpt l≠0:=ne_of_gt hl
  field_simp [N]
  <;> ring <;> simp

#print axioms threeOpt_tendsto
#print axioms threeCorrelationRatio_limit
end
end MathProofs.CorrelationGapBlock
