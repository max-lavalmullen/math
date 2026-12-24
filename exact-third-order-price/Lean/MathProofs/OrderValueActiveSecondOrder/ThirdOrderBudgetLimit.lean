import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem scalar_scaled_budget_limit (w z δ m:ℕ → ℝ)(b K l:ℝ)
    (hw:Tendsto w atTop atTop)
    (hm:∀ᶠ n in atTop,w n^2=z n ∧ z n^2=m n)
    (hδ:Tendsto δ atTop (𝓝 (2*b/5)))
    (hl:Tendsto (fun n=>w n*(δ n-2*b/5)) atTop (𝓝 l)):
    Tendsto (fun n=>w n*(δ n*((5/2)*((m n+1)*(m n+2))/(m n)^2+90*K/z n)-b))
      atTop (𝓝 (5/2*l)):=by
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have W3:Tendsto (fun n=>(w n)⁻¹^3) atTop (𝓝 0):=by simpa using W.pow 3
  have W7:Tendsto (fun n=>(w n)⁻¹^7) atTop (𝓝 0):=by simpa using W.pow 7
  let E (n:ℕ):ℝ:=δ n*((5/2)*(3*(w n)⁻¹^3+2*(w n)⁻¹^7)+90*K*(w n)⁻¹)
  have ET:Tendsto E atTop (𝓝 0):=by
    convert hδ.mul (((tendsto_const_nhds (x:=(5/2:ℝ))).mul (((tendsto_const_nhds (x:=(3:ℝ))).mul W3).add ((tendsto_const_nhds (x:=(2:ℝ))).mul W7))).add ((tendsto_const_nhds (x:=90*K)).mul W)) using 1 <;> simp [E]
  have C:Tendsto (fun n=>(5/2)*(w n*(δ n-2*b/5))+E n) atTop (𝓝 (5/2*l)):=by simpa using ((tendsto_const_nhds (x:=(5/2:ℝ))).mul hl).add ET
  apply C.congr'
  filter_upwards [hm,hw.eventually (eventually_gt_atTop (0:ℝ))] with n H wp
  obtain ⟨H1,H2⟩:=H
  dsimp [E]
  rw [←H2,←H1]
  rw [inv_pow,inv_pow]
  simp only [←one_div]
  field_simp [wp.ne'] <;> ring_nf

#print axioms scalar_scaled_budget_limit
end
end HeterogeneousSure
end OrderValue
