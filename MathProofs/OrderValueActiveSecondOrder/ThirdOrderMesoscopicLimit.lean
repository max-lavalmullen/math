import MathProofs.OrderValueActiveSecondOrder.SlackRigidityLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- In a second-order sharp family, a mesoscopic rank chosen below the
critical budget threshold yields an eventual positive third-order margin. -/
theorem mesoscopic_lower_limit (z w t k δ:ℕ→ℝ)(K b α c:ℝ)
    (bp:0<b)(ap:0<α)(ac:α^2<6*b)(cc:c<α/(25*b^2))
    (hw:Tendsto w atTop atTop)
    (ht:Tendsto (fun n=>t n/z n) atTop (𝓝 b))
    (hk:Tendsto (fun n=>k n/w n) atTop (𝓝 α))
    (hδ:Tendsto δ atTop (𝓝 (2*b/5)))
    (hwz:∀ᶠ n in atTop,w n^2=z n)
    (h:∀ᶠ n in atTop,
      let m:ℝ:=(z n)^2
      let F:ℝ:=(m-t n)*(m-t n+1)/2
      F*k n*(k n+1)≤3*(z n)^4*t n →
      F*k n/(5*(z n)^3*(t n)^2)≤
        δ n*((5/2)*((m+1)*(m+2))/m^2+90*K/z n)-b):
    ∀ᶠ n in atTop,c≤w n*(δ n-2*b/5):=by
  let F (n:ℕ):ℝ:=((z n)^2-t n)*((z n)^2-t n+1)/2
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have Z:Tendsto (fun n=>(z n)⁻¹) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>(w n)⁻¹^2) atTop (𝓝 0) by simpa using W.pow 2).congr'
    filter_upwards [hwz,hw.eventually (eventually_gt_atTop (0:ℝ))] with n H hp
    rw [←H];ring
  have pos:∀ᶠ n in atTop,0<w n ∧ 0<z n ∧ 0<t n:=by
    filter_upwards [hwz,hw.eventually (eventually_gt_atTop (0:ℝ)),ht.eventually_const_lt bp] with n H wp tp
    have zp:0<z n:=by rw [←H];positivity
    exact ⟨wp,zp,(div_pos_iff.mp tp).resolve_right (fun h=>not_lt_of_ge zp.le h.2) |>.1⟩
  have V:Tendsto (fun n=>t n/z n*(z n)⁻¹) atTop (𝓝 0):=by simpa using ht.mul Z
  have Z2:Tendsto (fun n=>(z n)⁻¹^2) atTop (𝓝 0):=by simpa using Z.pow 2
  have B:Tendsto (fun n=>F n/(z n)^4) atTop (𝓝 (1/2:ℝ)):=by
    have H:Tendsto (fun n=>(1-t n/z n*(z n)⁻¹)*(1-t n/z n*(z n)⁻¹+(z n)⁻¹^2)/2) atTop (𝓝 (1/2:ℝ)):=by
      convert (((tendsto_const_nhds (x:=(1:ℝ))).sub V).mul (((tendsto_const_nhds (x:=(1:ℝ))).sub V).add Z2)).div_const (2:ℝ) using 1 <;> norm_num
    apply H.congr'
    filter_upwards [pos] with n hn
    dsimp [F];rw [inv_pow];simp only [←one_div];field_simp [hn.2.1.ne'] <;> ring_nf
    have I : z n^6*(z n)⁻¹^6=1:=by rw [←mul_pow,mul_inv_cancel₀ hn.2.1.ne',one_pow]
    linear_combination (-t n+(t n)^2-(z n)^2*t n*2+(z n)^2+(z n)^4)*I
  have K1:Tendsto (fun n=>(k n+1)/w n) atTop (𝓝 α):=by
    convert hk.add W using 1
    · ext n;ring
    · ring
  have M:Tendsto (fun n=>F n/(z n)^4*(k n/w n)*((k n+1)/w n)/(t n/z n)) atTop (𝓝 (α^2/(2*b))):=by
    convert (((B.mul hk).mul K1).div ht bp.ne') using 1
    ring
  have ml:α^2/(2*b)<3:=(div_lt_iff₀ (by positivity)).mpr (by linarith only [ac])
  have condition:∀ᶠ n in atTop,F n*k n*(k n+1)≤3*(z n)^4*t n:=by
    filter_upwards [M.eventually_lt_const ml,pos,hwz] with n I hn H
    have D:(z n)^4*t n>0:=mul_pos (pow_pos hn.2.1 _) hn.2.2
    have E:F n/(z n)^4*(k n/w n)*((k n+1)/w n)/(t n/z n)=
        F n*k n*(k n+1)/((z n)^4*t n):=by
      field_simp [hn.1.ne',hn.2.1.ne',hn.2.2.ne']
      rw [←H]
      ring
    rw [E] at I
    simpa only [mul_assoc] using ((div_lt_iff₀ D).mp I).le
  have R:Tendsto (fun n=>F n/(z n)^4*(k n/w n)/(5*(t n/z n)^2)) atTop (𝓝 (α/(10*b^2))):=by
    convert (B.mul hk).div ((tendsto_const_nhds (x:=(5:ℝ))).mul (ht.pow 2)) (by positivity : 5*b^2≠0) using 1
    ring
  have W3:Tendsto (fun n=>(w n)⁻¹^3) atTop (𝓝 0):=by simpa using W.pow 3
  have W7:Tendsto (fun n=>(w n)⁻¹^7) atTop (𝓝 0):=by simpa using W.pow 7
  let E (n:ℕ):ℝ:=δ n*((5/2)*(3*(w n)⁻¹^3+2*(w n)⁻¹^7)+90*K*(w n)⁻¹)
  have ET:Tendsto E atTop (𝓝 0):=by
    convert hδ.mul (((tendsto_const_nhds (x:=(5/2:ℝ))).mul (((tendsto_const_nhds (x:=(3:ℝ))).mul W3).add ((tendsto_const_nhds (x:=(2:ℝ))).mul W7))).add ((tendsto_const_nhds (x:=90*K)).mul W)) using 1 <;> simp [E]
  have J:∀ᶠ n in atTop,
    F n/(z n)^4*(k n/w n)/(5*(t n/z n)^2)-E n≤(5/2)*w n*(δ n-2*b/5):=by
    filter_upwards [h,condition,pos,hwz] with n hn hc hp hz
    have I:=hn hc
    have I':=mul_le_mul_of_nonneg_left I hp.1.le
    change w n*(F n*k n/(5*(z n)^3*(t n)^2))≤w n*(δ n*((5/2)*(((z n)^2+1)*((z n)^2+2))/((z n)^2)^2+90*K/z n)-b) at I'
    have E1:w n*(F n*k n/(5*(z n)^3*(t n)^2))=F n/(z n)^4*(k n/w n)/(5*(t n/z n)^2):=by
      field_simp [hp.1.ne',hp.2.1.ne',hp.2.2.ne']
      rw [←hz];ring
    have E2:w n*(δ n*((5/2)*(((z n)^2+1)*((z n)^2+2))/((z n)^2)^2+90*K/z n)-b)=
        (5/2)*w n*(δ n-2*b/5)+E n:=by
      dsimp [E]
      rw [←hz]
      rw [inv_pow, inv_pow]
      simp only [←one_div]
      field_simp [hp.1.ne'] <;> ring_nf
      have I:w n^11*(w n)⁻¹^11=1:=by rw [←mul_pow,mul_inv_cancel₀ hp.1.ne',one_pow]
      linear_combination -(w n^3*δ n*10+w n^7*δ n*15+w n^9*δ n*K*180+(w n^11*δ n*5-w n^11*b*2))*I
    rw [E1,E2] at I'
    linarith only [I']
  have T:Tendsto (fun n=>F n/(z n)^4*(k n/w n)/(5*(t n/z n)^2)-E n) atTop (𝓝 (α/(10*b^2))):=by simpa using R.sub ET
  have L:(5/2)*c<α/(10*b^2):=by
    apply (lt_div_iff₀ (by positivity : 0<10*b^2)).mpr
    have H: c*(25*b^2)<α:=(lt_div_iff₀ (by positivity)).mp cc
    convert H using 1 <;> ring
  filter_upwards [T.eventually_const_lt L,J] with n I H
  linarith only [I,H]

#print axioms mesoscopic_lower_limit
end
end HeterogeneousSure
end OrderValue
