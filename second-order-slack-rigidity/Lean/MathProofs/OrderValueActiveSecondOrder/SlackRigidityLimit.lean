import MathProofs.OrderValueActiveSecondOrder.RigidityLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section

/-- Sharp second-order near-optimality forces all three normalized
slack sources to vanish, not merely the crossing displacement. -/
theorem second_order_slack_limits (z δ A B q:ℕ→ℝ)(K b:ℝ)
    (hz:Tendsto z atTop atTop)(hδ:Tendsto δ atTop (𝓝 (2*b/5)))
    (h:∀ᶠ n in atTop,0≤A n ∧ 0≤B n ∧ 0≤q n ∧
      A n/z n+(z n/5)*q n+(1/5)*(B n/(z n)^3)≤δ n*((5/2)*((z n)^2+1)*((z n)^2+2)/(z n)^4+90*K/(z n))-b):
    Tendsto (fun n=>A n/z n) atTop (𝓝 0) ∧
    Tendsto (fun n=>B n/(z n)^3) atTop (𝓝 0) ∧
    Tendsto (fun n=>z n*q n) atTop (𝓝 0):=by
  have Z:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hz
  have Z2:Tendsto (fun n=>(z n)⁻¹^2) atTop (𝓝 0):=by simpa using Z.pow 2
  have D:Tendsto (fun n=>(1+(z n)⁻¹^2)*(1+2*(z n)⁻¹^2)) atTop (𝓝 (1:ℝ)):=by
    convert (tendsto_const_nhds.add Z2).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul Z2)) using 1 <;> norm_num
  have W:Tendsto (fun n=>(5/2)*((z n)^2+1)*((z n)^2+2)/(z n)^4+90*K/(z n)) atTop (𝓝 (5/2:ℝ)):=by
    have E:Tendsto (fun n=>(5/2:ℝ)*((1+(z n)⁻¹^2)*(1+2*(z n)⁻¹^2))+90*K*(z n)⁻¹) atTop (𝓝 (5/2:ℝ)):=by
      convert (tendsto_const_nhds.mul D).add (tendsto_const_nhds.mul Z) using 1 <;> norm_num
    apply E.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    field_simp [hn.ne'] <;> ring
  let S (n:ℕ):ℝ:=δ n*((5/2)*((z n)^2+1)*((z n)^2+2)/(z n)^4+90*K/(z n))-b
  have LS:Tendsto S atTop (𝓝 0):=by
    convert (hδ.mul W).sub tendsto_const_nhds using 1
    ring
  have bounds:∀ᶠ n in atTop,|A n/z n-0|≤1*S n ∧ |B n/(z n)^3-0|≤5*S n ∧ |z n*q n-0|≤5*S n:=by
    filter_upwards [h,hz.eventually (eventually_gt_atTop (0:ℝ))] with n H zn
    obtain ⟨An,Bn,qn,I⟩:=H
    change A n/z n+(z n/5)*q n+(1/5)*(B n/(z n)^3)≤S n at I
    have ap:0≤A n/z n:=by positivity
    have bp:0≤B n/(z n)^3:=by positivity
    have qp:0≤z n*q n:=by positivity
    rw [sub_zero,sub_zero,sub_zero,abs_of_nonneg ap,abs_of_nonneg bp,abs_of_nonneg qp]
    constructor
    · nlinarith only [I,ap,bp,qp]
    constructor <;> nlinarith only [I,ap,bp,qp]
  exact ⟨dominated_absolute_limit _ _ 0 1 LS (bounds.mono fun _ h=>h.1),
    dominated_absolute_limit _ _ 0 5 LS (bounds.mono fun _ h=>h.2.1),
    dominated_absolute_limit _ _ 0 5 LS (bounds.mono fun _ h=>h.2.2)⟩

#print axioms second_order_slack_limits
end
end HeterogeneousSure
end OrderValue
