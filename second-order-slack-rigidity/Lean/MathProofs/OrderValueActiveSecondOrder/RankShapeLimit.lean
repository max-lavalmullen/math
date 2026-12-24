import MathProofs.OrderValueActiveSecondOrder.SlackRigidityLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section

/- At every rank comparable to the optimal crossing scale, the
normalized revealed rank profile is asymptotically linear. -/
set_option maxHeartbeats 1000000 in
theorem rank_shape_limit (z r t A B v:ℕ→ℝ)(s b:ℝ)(sp:0<s)(bp:0<b)
    (hz:Tendsto z atTop atTop)(hr:Tendsto (fun n=>r n/z n) atTop (𝓝 s))
    (ht:Tendsto (fun n=>t n/z n) atTop (𝓝 b))
    (hA:Tendsto (fun n=>A n/z n) atTop (𝓝 0))
    (hB:Tendsto (fun n=>B n/(z n)^3) atTop (𝓝 0))
    (h:∀ᶠ n in atTop,0≤A n ∧ 0≤B n ∧
      (|v n-r n/t n|≤1/(t n-1)+2*A n/(r n+1) ∨ |v n-r n/t n|≤4*r n*B n/(z n)^4)):
    Tendsto v atTop (𝓝 (s/b)):=by
  have Z:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hz
  have tInf:Tendsto t atTop atTop:=by
    have H:=hz.atTop_mul_pos bp ht
    apply H.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    field_simp
  have rInf:Tendsto r atTop atTop:=by
    have H:=hz.atTop_mul_pos sp hr
    apply H.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop (0:ℝ))] with n hn
    field_simp
  have T:Tendsto (fun n=>t n-1) atTop atTop:=by
    apply tendsto_atTop.2
    intro C
    filter_upwards [tInf.eventually (eventually_ge_atTop (C+1))] with n H
    linarith
  have E1:Tendsto (fun n=>1/(t n-1)) atTop (𝓝 0):=by simpa [one_div] using tendsto_inv_atTop_zero.comp T
  have R:Tendsto (fun n=>(r n+1)/z n) atTop (𝓝 s):=by
    have G:=hr.add Z
    convert G using 1
    · ext n;ring
    · ring
  have E2:Tendsto (fun n=>2*A n/(r n+1)) atTop (𝓝 0):=by
    have G: Tendsto (fun n=>2*(A n/z n)/((r n+1)/z n)) atTop (𝓝 0):=by
      convert ((tendsto_const_nhds (x:=(2:ℝ))).mul hA).div R sp.ne' using 1 <;> simp
    apply G.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop (0:ℝ)),rInf.eventually (eventually_gt_atTop (0:ℝ))] with n zn rn
    field_simp <;> ring
  have E3:Tendsto (fun n=>4*r n*B n/(z n)^4) atTop (𝓝 0):=by
    have G:Tendsto (fun n=>4*(r n/z n)*(B n/(z n)^3)) atTop (𝓝 0):=by
      convert ((tendsto_const_nhds (x:=(4:ℝ))).mul hr).mul hB using 1 <;> simp
    convert G using 1
    ext n;ring
  have Err:Tendsto (fun n=>1/(t n-1)+2*A n/(r n+1)+4*r n*B n/(z n)^4) atTop (𝓝 0):=by
    convert (E1.add E2).add E3 using 1 <;> simp
  have Rratio:Tendsto (fun n=>r n/t n) atTop (𝓝 (s/b)):=by
    have G:=hr.div ht bp.ne'
    apply G.congr'
    filter_upwards [hz.eventually (eventually_gt_atTop (0:ℝ)),tInf.eventually (eventually_gt_atTop (0:ℝ))] with n zn tn
    field_simp
  have Bounds:∀ᶠ n in atTop,|v n-r n/t n|≤1/(t n-1)+2*A n/(r n+1)+4*r n*B n/(z n)^4:=by
    filter_upwards [h,hz.eventually (eventually_gt_atTop (0:ℝ)),rInf.eventually (eventually_gt_atTop (0:ℝ)),tInf.eventually (eventually_gt_atTop (1:ℝ))] with n H zn rn tn
    obtain ⟨An,Bn,I⟩:=H
    have P:0≤1/(t n-1):=div_nonneg (by norm_num) (by linarith)
    have Q:0≤2*A n/(r n+1):=by positivity
    have J:0≤4*r n*B n/(z n)^4:=by positivity
    rcases I with I|I <;> linarith only [I,P,Q,J]
  have Diff:Tendsto (fun n=>v n-r n/t n) atTop (𝓝 0):=by
    apply Metric.tendsto_nhds.2
    intro ε ep
    filter_upwards [Bounds,Err.eventually_lt_const ep] with n H J
    rw [Real.dist_eq,sub_zero]
    exact H.trans_lt J
  convert Diff.add Rratio using 1
  · ext n;ring
  · ring

#print axioms rank_shape_limit
end
end HeterogeneousSure
end OrderValue
