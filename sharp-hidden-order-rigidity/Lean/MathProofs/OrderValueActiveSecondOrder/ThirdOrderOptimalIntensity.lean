import MathProofs.OrderValueActiveSecondOrder.ThirdOrderExactScalar
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section

/-- Equality in the third-order mesoscopic cost forces the unique
optimal high-surplus intensity. -/
theorem optimal_intensity_rigid (b γ:ℝ)(bp:0<b)(γn:0 ≤ γ)
    (bound:∀ L:ℝ,0<L → mesoscopicIntegral b γ L+γ ≤ 2/Real.sqrt b):
    γ=1/Real.sqrt b:=by
  have sp:0<Real.sqrt b:=Real.sqrt_pos.2 bp
  have γp:0<γ:=by
    rcases eq_or_lt_of_le γn with h|h
    · have E:=bound (2/Real.sqrt b+1) (by positivity)
      rw [←h] at E
      simp [mesoscopicIntegral] at E
      norm_num at E
    · exact h
  have Ex:Tendsto (fun L:ℝ=>Real.exp (-b*γ*L)) atTop (𝓝 0):=by
    have B:Tendsto (fun L:ℝ=>(b*γ)*L) atTop atTop:=(tendsto_const_mul_atTop_of_pos (mul_pos bp γp)).2 tendsto_id
    have N:=tendsto_neg_atTop_atBot.comp B
    exact (Real.tendsto_exp_atBot.comp N).congr (fun _=>by simp [Function.comp_def] <;> ring)
  have I:Tendsto (fun L:ℝ=>mesoscopicIntegral b γ L) atTop (𝓝 (1/(b*γ))) :=by
    unfold mesoscopicIntegral
    simp only [γp.ne',if_false]
    convert ((tendsto_const_nhds (x:=(1:ℝ))).sub Ex).div_const (b*γ) using 1 <;> norm_num
  have H:=le_of_tendsto (I.add (tendsto_const_nhds (x:=γ))) (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L lp
    exact bound L lp)
  let s:=Real.sqrt b
  have s2:s^2=b:=Real.sq_sqrt bp.le
  have mulp:0<s^2*γ:=by positivity
  have J:=mul_le_mul_of_nonneg_right H mulp.le
  have E:(1/(b*γ)+γ)*(s^2*γ)=1+s^2*γ^2:=by rw [←s2];field_simp <;> ring
  have E2:2/Real.sqrt b*(s^2*γ)=2*s*γ:=by change 2/s*(s^2*γ)=2*s*γ;field_simp <;> ring
  rw [E,E2] at J
  have Z:(s*γ-1)^2=0:=(le_antisymm (by nlinarith only [J]) (sq_nonneg _))
  have Z0:s*γ-1=0:=sq_eq_zero_iff.mp Z
  change γ=1/s
  apply (eq_div_iff sp.ne').mpr
  linarith only [Z0,mul_comm s γ]

#print axioms optimal_intensity_rigid
end
end HeterogeneousSure
end OrderValue
