import MathProofs.OrderValueActiveSecondOrder.ThirdOrderLinkedData
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderSharpSaturationFamily
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- All the parameters required by the fourth-order rank argument are
forced at leading order by the existing third-order sharpness theorem. -/
theorem fourth_certificate_limits (m:ℕ→ℕ)(z w δ lam:ℕ→ℝ)(b K l:ℝ)
    (Q:∀ n,ExactThirdOrderData (m n) (z n) b (δ n) K (lam n))
    (bp:0<b)(b2:b^2=2/5)
    (hw:Tendsto w atTop atTop)
    (hm:∀ᶠ n in atTop,w n^2=z n ∧ z n^2=(m n:ℝ))
    (hlam:Tendsto lam atTop (𝓝 (2/5)))
    (hδ:Tendsto δ atTop (𝓝 (2*b/5)))
    (hl:Tendsto (fun n=>w n*(δ n-2*b/5)) atTop (𝓝 l))
    (hsharp:l=4/(5*Real.sqrt b))
    (joint:∀ᶠ n in atTop,5/2*(Q n).Y+3/2*(Q n).baseline≤(Q n).q):
    Tendsto (fun n=>((Q n).t:ℝ)/w n^2) atTop (𝓝 b) ∧
    Tendsto (fun n=>w n^2*(Q n).p) atTop (𝓝 (1/b)) ∧
    Tendsto (fun n=>w n^2*(Q n).pfull) atTop (𝓝 (1/b)) ∧
    Tendsto (fun n=>w n^3*(Q n).Y) atTop (𝓝 (1/Real.sqrt b)) ∧
    Tendsto (fun n=>w n^3*(Q n).baseline) atTop (𝓝 0) ∧
    Tendsto (fun n=>(Q n).p*((Q n).t:ℝ)-1) atTop (𝓝 0):=by
  let S n:=δ n*((5/2)*(((m n:ℝ)+1)*((m n:ℝ)+2))/(m n:ℝ)^2+90*K/z n)-b
  have hS:Tendsto (fun n=>w n*S n) atTop (𝓝 (5/2*l)):=
    scalar_scaled_budget_limit w z δ (fun n=>(m n:ℝ)) b K l hw hm hδ hl
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have wp:∀ᶠ n in atTop,0<w n:=hw.eventually (eventually_gt_atTop 0)
  have hS0:Tendsto S atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>w n*S n*(w n)⁻¹) atTop (𝓝 0) by simpa using hS.mul W).congr'
    filter_upwards [wp] with n H
    field_simp
  have zp:∀ᶠ n in atTop,0<z n:=by filter_upwards [wp,hm] with n H J;rw [←J.1];positivity
  have lp:∀ᶠ n in atTop,1/5≤lam n:=(hlam.eventually_const_lt (show (1/5:ℝ)<2/5 by norm_num)).mono fun _ H=>H.le
  let t (n:ℕ):ℕ:=(Q n).t
  have ht:Tendsto (fun n=>(t n:ℝ)/z n) atTop (𝓝 b):=by
    apply crossing_scale_limit _ S b bp hS0
    filter_upwards [zp,lp] with n J L
    have tp:0<(t n:ℝ):=by exact_mod_cast (show 0<t n by exact (Q n).tpos)
    have A:0≤(Q n).A/z n:=div_nonneg (Q n).An J.le
    have B:0≤lam n*z n*(Q n).q:=mul_nonneg (mul_nonneg (by linarith) J.le) (Q n).qn
    have D:0≤lam n*((Q n).D/z n^3):=mul_nonneg (by linarith) (div_nonneg (Q n).Dn (pow_nonneg J.le _))
    exact ⟨div_pos tp J,by have H:=(Q n).bound;change _≤S n at H;linarith only [H,A,B,D]⟩
  have ranks:=eventual_midpoint m w z t b hw hm ht
  let V:=max 1 (5/2*l+1)
  have Vp:0<V:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have VL:5/2*l<V:=by linarith only [le_max_right 1 (5/2*l+1)]
  have H:∀ᶠ n in atTop,0≤w n^2*((Q n).pfull-1/t n) ∧ w n^2*((Q n).pfull-1/t n)≤200*V/w n ∧
      0≤w n^2*((Q n).p-1/t n) ∧ w n^2*((Q n).p-1/t n)≤200*V/w n:=by
    filter_upwards [wp,zp,hm,lp,hS.eventually_lt_const VL,ranks] with n H0 J M L B R
    obtain ⟨r,tr,rm,tail,rat⟩:=R
    have E:=finite_exact_rate_bounds (m n) (z n) (w n) b (δ n) K (lam n) V (Q n) H0 J M.1 M.2 L Vp.le B.le r tr rm tail rat
    exact ⟨E.2.2.2.2.1,E.2.2.2.2.2.1,E.2.2.2.2.2.2.1,E.2.2.2.2.2.2.2.1⟩
  have R0:Tendsto (fun n=>w n^2*((Q n).pfull-1/t n)) atTop (𝓝 0):=
    vanishing_scaled_bound w _ (200*V) hw (H.mono fun _ I=>by rw [abs_of_nonneg I.1];exact I.2.1)
  have P0:Tendsto (fun n=>w n^2*((Q n).p-1/t n)) atTop (𝓝 0):=
    vanishing_scaled_bound w _ (200*V) hw (H.mono fun _ I=>by rw [abs_of_nonneg I.2.2.1];exact I.2.2.2)
  have T:Tendsto (fun n=>(t n:ℝ)/w n^2) atTop (𝓝 b):=ht.congr' (hm.mono fun n J=>by simpa only [J.1] using (rfl : (t n:ℝ)/z n=(t n:ℝ)/z n))
  have I:Tendsto (fun n=>w n^2/t n) atTop (𝓝 (1/b)):=by
    convert T.inv₀ bp.ne' using 1 <;> simp [div_eq_mul_inv]
  have FF:Tendsto (fun n=>w n^2*(Q n).pfull) atTop (𝓝 (1/b)):=by
    convert R0.add I using 1
    · ext n;ring
    · ring
  have PP:Tendsto (fun n=>w n^2*(Q n).p) atTop (𝓝 (1/b)):=by
    convert P0.add I using 1
    · ext n;ring
    · ring
  have YT:=exact_sharp_intensity_family m z w δ lam b K l Q bp b2 hw hm hlam hδ hl hsharp
  have Sat:=exact_sharp_saturation_family m z w δ lam b K l Q bp b2 hw hm hlam hδ hl hsharp
  have qT:=Sat.2.2.1
  let G0 n:ℝ:=w n^3*((Q n).q-5/2*(Q n).Y)
  have G0T:Tendsto G0 atTop (𝓝 0):=by
    convert qT.sub ((tendsto_const_nhds (x:=(5/2:ℝ))).mul YT) using 1
    · ext n;dsimp [G0];ring
    · ring
  have B0T:Tendsto (fun n=>w n^3*(Q n).baseline) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (tendsto_const_nhds (x:=(2/3:ℝ))).mul G0T)
    · filter_upwards [wp] with n H
      exact mul_nonneg (pow_nonneg H.le _) (Q n).basen
    · filter_upwards [wp,joint] with n H J
      have K:=mul_le_mul_of_nonneg_right J (pow_nonneg H.le 3)
      dsimp [G0]
      nlinarith only [K]
  have tau:Tendsto (fun n=>(Q n).p*((Q n).t:ℝ)-1) atTop (𝓝 0):=by
    have E:(1/b)*b-1=0:=by field_simp [bp.ne'] <;> ring
    have L:=(PP.mul T).sub (tendsto_const_nhds (x:=(1:ℝ)))
    rw [E] at L
    apply L.congr'
    filter_upwards [wp] with n H
    dsimp [t];field_simp [H.ne'] <;> ring
  exact ⟨T,PP,FF,YT,B0T,tau⟩

#print axioms fourth_certificate_limits
end
end HeterogeneousSure
end OrderValue
