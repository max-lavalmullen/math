import MathProofs.OrderValueActiveSecondOrder.IntegerParameters
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRateBounds
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderScaledBudget
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderIndividualBudget
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderComponentTransfer
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Population limit once the third-order correction and the scaled high
surplus mean converge. No assumption on the actual allocation of high
surpluses is needed. -/
theorem exact_profile_component_bounds (m:ℕ → ℕ)(z w δ lam:ℕ → ℝ)(b K l γ:ℝ)
    (Q:∀ n,ExactThirdOrderData (m n) (z n) b (δ n) K (lam n))
    (bp:0<b)(b2:b^2=2/5)(γn:0 ≤ γ)
    (hw:Tendsto w atTop atTop)
    (hm:∀ᶠ n in atTop,w n^2=z n ∧ z n^2=(m n:ℝ))
    (hlam:Tendsto lam atTop (𝓝 (2/5)))
    (hS:Tendsto (fun n=>w n*(δ n*((5/2)*(((m n:ℝ)+1)*((m n:ℝ)+2))/(m n:ℝ)^2+90*K/z n)-b)) atTop (𝓝 (5/2*l)))
    (ht:Tendsto (fun n=>((Q n).t:ℝ)/z n) atTop (𝓝 b))
    (hY:Tendsto (fun n=>w n^3*(Q n).Y) atTop (𝓝 γ))
    (rates:∀ᶠ n in atTop,∃ r:ℕ,(Q n).t<r ∧ r ≤ m n ∧
       (m n:ℝ)/2 ≤ (m n:ℝ)-(r:ℝ) ∧ (m n:ℝ)-(r:ℝ) ≤ 4*((r:ℝ)-((Q n).t:ℝ))):
    ∀ a d:ℝ,
    Tendsto (fun n=>(Q n).A/w n) atTop (𝓝 a) →
    Tendsto (fun n=>(Q n).D/w n^5) atTop (𝓝 d) →
    ∀ L:ℝ,0<L → mesoscopicIntegral b γ L/2 ≤ a ∧ mesoscopicIntegral b γ L/(2*b^2) ≤ d:=by
  intro a d hA hDlim
  let t (n:ℕ):ℝ:=(Q n).t
  let S n:=w n*(δ n*((5/2)*(((m n:ℝ)+1)*((m n:ℝ)+2))/(m n:ℝ)^2+90*K/z n)-b)
  let V:=max 1 (5/2*l+1)
  have Vp:0<V:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have SV:5/2*l<V:=by linarith [le_max_right 1 (5/2*l+1)]
  have wp:∀ᶠ n in atTop,0<w n:=hw.eventually (eventually_gt_atTop 0)
  have zp:∀ᶠ n in atTop,0<z n:=by filter_upwards [wp,hm] with n H J;rw [←J.1];positivity
  have lp:∀ᶠ n in atTop,1/5 ≤ lam n:=(hlam.eventually_const_lt (by norm_num: (1/5:ℝ)<2/5)).mono fun _ H=>H.le
  have H:∀ᶠ n in atTop,0 ≤ w n^2*(Q n).baseline ∧ w n^2*(Q n).baseline ≤ (10*V/3)/w n ∧
      0 ≤ w n^2*((Q n).pfull-1/t n) ∧ w n^2*((Q n).pfull-1/t n) ≤ 200*V/w n ∧
      0 ≤ w n^2*((Q n).p-1/t n) ∧ w n^2*((Q n).p-1/t n) ≤ 200*V/w n ∧
      |w n^2*((Q n).p-(Q n).pfull)| ≤ 200*V/w n:=by
    filter_upwards [wp,zp,hm,lp,hS.eventually_lt_const SV,rates] with n H0 J M L B R
    obtain ⟨r,tr,rm,tail,rat⟩:=R
    exact (finite_exact_rate_bounds (m n) (z n) (w n) b (δ n) K (lam n) V (Q n) H0 J M.1 M.2 L Vp.le B.le r tr rm tail rat).2.2
  have B0:Tendsto (fun n=>w n^2*(Q n).baseline) atTop (𝓝 0):=
    vanishing_scaled_bound w _ (10*V/3) hw (H.mono fun _ I=>by rw [abs_of_nonneg I.1];exact I.2.1)
  have R0:Tendsto (fun n=>w n^2*((Q n).pfull-1/t n)) atTop (𝓝 0):=
    vanishing_scaled_bound w _ (200*V) hw (H.mono fun _ I=>by rw [abs_of_nonneg I.2.2.1];exact I.2.2.2.1)
  have P0:Tendsto (fun n=>w n^2*((Q n).p-1/t n)) atTop (𝓝 0):=
    vanishing_scaled_bound w _ (200*V) hw (H.mono fun _ I=>by rw [abs_of_nonneg I.2.2.2.2.1];exact I.2.2.2.2.2.1)
  have PP0:Tendsto (fun n=>w n^2*((Q n).p-(Q n).pfull)) atTop (𝓝 0):=
    vanishing_scaled_bound w _ (200*V) hw (H.mono fun _ I=>I.2.2.2.2.2.2)
  have T:Tendsto (fun n=>t n/w n^2) atTop (𝓝 b):=ht.congr' (hm.mono fun n J=>by change t n/z n=t n/w n^2;rw [J.1])
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have W2:Tendsto (fun n=>(w n)⁻¹^2) atTop (𝓝 0):=by simpa using W.pow 2
  have T1:Tendsto (fun n=>(t n-1)/w n^2) atTop (𝓝 b):=by
    convert T.sub W2 using 1
    · ext n;ring
    · ring
  have I:Tendsto (fun n=>w n^2/t n) atTop (𝓝 (1/b)):=by
    convert T.inv₀ bp.ne' using 1 <;> simp [div_eq_mul_inv]
  have I1:Tendsto (fun n=>w n^2/(t n-1)) atTop (𝓝 (1/b)):=by
    convert T1.inv₀ bp.ne' using 1 <;> simp [div_eq_mul_inv]
  have FF:Tendsto (fun n=>w n^2*(Q n).pfull) atTop (𝓝 (1/b)):=by
    convert R0.add I using 1
    · ext n;ring
    · ring
  have PP:Tendsto (fun n=>w n^2*(Q n).p) atTop (𝓝 (1/b)):=by
    convert P0.add I using 1
    · ext n;ring
    · ring
  have capPos:∀ᶠ n in atTop,0<(Q n).pfull-(Q n).baseline:=by
    filter_upwards [(FF.sub B0).eventually_const_lt (show 0<(1/b)-0 by rw [sub_zero];exact one_div_pos.mpr bp),wp] with n J H
    change 0<w n^2*(Q n).pfull-w n^2*(Q n).baseline at J
    have I:0<w n^2*((Q n).pfull-(Q n).baseline):=by nlinarith only [J]
    exact (mul_pos_iff.mp I).resolve_right (fun L=>not_lt_of_ge (sq_nonneg _) L.1) |>.2
  have capEq:∀ᶠ n in atTop,(Q n).cap=(Q n).pfull-(Q n).baseline:=by
    filter_upwards [capPos] with n H
    rw [(Q n).max_relation,max_eq_right H.le]
  have CP:Tendsto (fun n=>w n^2*(Q n).cap) atTop (𝓝 (1/b)):=by
    apply (show Tendsto (fun n=>w n^2*(Q n).pfull-w n^2*(Q n).baseline) atTop (𝓝 (1/b)) by simpa using FF.sub B0).congr'
    filter_upwards [capEq] with n H
    rw [H];ring
  have CPE:∀ᶠ n in atTop,0<(Q n).cap:=by filter_upwards [capEq,capPos] with n H J;rw [H];exact J
  have Pdiff:Tendsto (fun n=>w n^2*((Q n).p-(Q n).baseline-(Q n).cap)) atTop (𝓝 0):=by
    apply PP0.congr'
    filter_upwards [capEq] with n H
    rw [H];ring
  have Hdiff:Tendsto (fun n=>w n^2*(1/(t n-1)-(Q n).p)) atTop (𝓝 0):=by
    convert I1.sub PP using 1
    · ext n;ring
    · ring
  have bound (L:ℝ)(Lp:0<L):mesoscopicIntegral b γ L/2 ≤ a ∧ mesoscopicIntegral b γ L/(2*b^2) ≤ d:=by
    let k (n:ℕ):ℕ:=secondZ L (w n)
    have kL:Tendsto (fun n=>(k n:ℝ)/w n) atTop (𝓝 L):=(secondZ_ratio_limit L Lp).comp hw
    have kw:Tendsto (fun n=>(k n:ℝ)/w n^2) atTop (𝓝 0):=by
      convert kL.mul W using 1
      · ext n;ring
      · ring
    have k1:∀ᶠ n in atTop,1 ≤ k n:=by
      filter_upwards [kL.eventually_const_lt Lp,wp] with n H J
      have I:0<(k n:ℝ):=(div_pos_iff.mp H).resolve_right (fun L=>not_lt_of_ge J.le L.2) |>.1
      exact_mod_cast (show (1:ℕ) ≤ k n by exact Nat.pos_of_ne_zero (by intro Z;rw [Z,Nat.cast_zero] at I;linarith))
    have kt:∀ᶠ n in atTop,k n<(Q n).t-1:=by
      filter_upwards [(T1.sub kw).eventually_const_lt (show 0<b-0 by linarith),wp] with n I J
      change 0<(t n-1)/w n^2-(k n:ℝ)/w n^2 at I
      rw [←sub_div] at I
      have Q0:0<t n-1-(k n:ℝ):=(div_pos_iff.mp I).resolve_right (fun L=>not_lt_of_ge (sq_nonneg _) L.2) |>.1
      have R:(k n:ℝ)+1<t n:=by linarith
      have Rn:k n+1<(Q n).t:=by dsimp [t] at R;exact_mod_cast R
      omega
    let σ n:ℝ:=(Q n).Y/(Q n).cap+(k n:ℝ)/((m n:ℝ)-(k n:ℝ))
    have sigmaA:Tendsto (fun n=>w n*((Q n).Y/(Q n).cap)) atTop (𝓝 (b*γ)):=by
      apply (show Tendsto (fun n=>(w n^3*(Q n).Y)/(w n^2*(Q n).cap)) atTop (𝓝 (b*γ)) by
        convert hY.div CP (by positivity : 1/b≠0) using 1
        field_simp <;> ring).congr'
      filter_upwards [wp,CPE] with n H J
      field_simp <;> ring
    have km:Tendsto (fun n=>(k n:ℝ)/w n^4) atTop (𝓝 0):=by
      convert kw.mul W2 using 1
      · ext n;ring
      · ring
    have sigmaB:Tendsto (fun n=>w n*((k n:ℝ)/((m n:ℝ)-(k n:ℝ)))) atTop (𝓝 0):=by
      have D:Tendsto (fun n=>1-(k n:ℝ)/w n^4) atTop (𝓝 (1:ℝ)):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub km
      apply (show Tendsto (fun n=>(k n:ℝ)/w n^2*(w n)⁻¹/(1-(k n:ℝ)/w n^4)) atTop (𝓝 0) by simpa using (kw.mul W).div D (by norm_num)).congr'
      filter_upwards [wp,hm,kt] with n H J Kt
      have M:w n^4=(m n:ℝ):=by rw [←J.2,←J.1];ring
      have Km:(k n:ℝ)<(m n:ℝ):=by exact_mod_cast (show k n<m n by have :=(Q n).tmax;omega)
      rw [←M] at Km
      rw [←M]
      field_simp [H.ne',show w n^4-(k n:ℝ)≠0 by linarith] <;> ring
    have Sig:Tendsto (fun n=>w n*σ n) atTop (𝓝 (b*γ)):=by
      convert sigmaA.add sigmaB using 1
      · ext n;dsimp [σ];ring
      · ring
    have S0:Tendsto σ atTop (𝓝 0):=by
      apply (show Tendsto (fun n=>w n*σ n*(w n)⁻¹) atTop (𝓝 0) by simpa using Sig.mul W).congr'
      filter_upwards [wp] with n H
      field_simp
    have σ01:∀ᶠ n in atTop,0 ≤ σ n ∧ σ n ≤ 1:=by
      filter_upwards [S0.eventually_lt_const (show (0:ℝ)<1 by norm_num),CPE,kt] with n H Cp Kt
      have Km:(k n:ℝ)<(m n:ℝ):=by exact_mod_cast (show k n<m n by have :=(Q n).tmax;omega)
      exact ⟨add_nonneg (div_nonneg (Q n).Yn Cp.le) (div_nonneg (by positivity) (sub_nonneg.mpr Km.le)),H.le⟩
    let C n:ℝ:=(t n-(k n:ℝ))/(2*z n)
    let E n:ℝ:=lam n*((m n:ℝ)-t n)*((m n:ℝ)-t n+1)/(2*z n^3*t n)
    have LC:Tendsto C atTop (𝓝 (b/2)):=by
      apply (show Tendsto (fun n=>(t n/w n^2-(k n:ℝ)/w n^2)/2) atTop (𝓝 (b/2)) by simpa using (T.sub kw).div_const 2).congr'
      filter_upwards [hm] with n H
      dsimp [C];rw [←H.1];ring
    have tw4:Tendsto (fun n=>t n/w n^4) atTop (𝓝 0):=by
      convert T.mul W2 using 1
      · ext n;ring
      · ring
    have W4:Tendsto (fun n=>(w n)⁻¹^4) atTop (𝓝 0):=by simpa using W.pow 4
    have LE:Tendsto E atTop (𝓝 (1/(5*b))) :=by
      have A:Tendsto (fun n=>1-t n/w n^4) atTop (𝓝 (1:ℝ)):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub tw4
      have B:Tendsto (fun n=>1-t n/w n^4+(w n)⁻¹^4) atTop (𝓝 (1:ℝ)):=by simpa using A.add W4
      have J:Tendsto (fun n=>lam n*(1-t n/w n^4)*(1-t n/w n^4+(w n)⁻¹^4)/(2*(t n/w n^2))) atTop (𝓝 (1/(5*b))) :=by
        convert ((hlam.mul A).mul B).div (tendsto_const_nhds.mul T) (by positivity : 2*b≠0) using 1
        ring
      apply J.congr'
      filter_upwards [wp,hm] with n H I
      have M:w n^4=(m n:ℝ):=by rw [←I.2,←I.1];ring
      have tp:0<t n:=by dsimp [t];exact_mod_cast (show 0<(Q n).t by have :=(Q n).tpos;omega)
      dsimp [E]
      rw [←M,←I.1,inv_pow]
      field_simp [H.ne',tp.ne'] <;> ring
    have pD:Tendsto (fun n=>w n*(k n:ℝ)*((Q n).p-(Q n).baseline-(Q n).cap)) atTop (𝓝 0):=by
      apply (show Tendsto (fun n=>(k n:ℝ)/w n*(w n^2*((Q n).p-(Q n).baseline-(Q n).cap))) atTop (𝓝 0) by simpa using kL.mul Pdiff).congr'
      filter_upwards [wp] with n H
      field_simp <;> ring
    have hD:Tendsto (fun n=>w n*(k n:ℝ)*(1/(t n-1)-(Q n).p)) atTop (𝓝 0):=by
      apply (show Tendsto (fun n=>(k n:ℝ)/w n*(w n^2*(1/(t n-1)-(Q n).p))) atTop (𝓝 0) by simpa using kL.mul Hdiff).congr'
      filter_upwards [wp] with n H
      field_simp <;> ring
    let C0 n:ℝ:=(t n-(k n:ℝ))/(2*w n^2)
    let E0 n:ℝ:=((m n:ℝ)-t n)*((m n:ℝ)-t n+1)/(2*w n^6*t n)
    have LC0:Tendsto C0 atTop (𝓝 (b/2)):=by
      apply LC.congr'
      filter_upwards [hm] with n H
      dsimp [C,C0];rw [H.1]
    have LE0:Tendsto E0 atTop (𝓝 (1/(2*b))) :=by
      apply (show Tendsto (fun n=>E n/lam n) atTop (𝓝 (1/(2*b))) by
        convert LE.div hlam (by norm_num : (2/5:ℝ)≠0) using 1
        field_simp [bp.ne'] <;> ring).congr'
      filter_upwards [hm,wp,lp] with n I H J
      have tp:0<t n:=by dsimp [t];exact_mod_cast (show 0<(Q n).t by have :=(Q n).tpos;omega)
      have lp0:lam n≠0:=by linarith
      dsimp [E,E0]
      rw [←I.1]
      field_simp [H.ne',tp.ne',lp0] <;> ring
    apply individual_mesoscopic_limit_transfer w (fun n=>(Q n).cap)
      (fun n=>(Q n).p-(Q n).baseline-(Q n).cap) (fun n=>1/(t n-1)-(Q n).p)
      C0 E0 (fun n=>(Q n).A/w n) (fun n=>(Q n).D/w n^5) σ k b γ L a d bp γn Lp hw kL CP Sig σ01 pD hD LC0 LE0 hA hDlim
    filter_upwards [wp,hm,k1,kt,CPE,σ01] with n H I K1 KT Cp Sig0
    have Z:=individual_scaled_budgets (m n) (z n) (w n) b (δ n) K (lam n) (Q n) H I.1 (k n)
      (by omega) K1 KT Cp (by dsimp [σ] at Sig0;linarith only [Sig0.2])
    have Hs:1-σ n=1-(Q n).Y/(Q n).cap-(k n:ℝ)/((m n:ℝ)-(k n:ℝ)):=by
      dsimp [σ];ring
    dsimp [C0,E0,t]
    rw [Hs]
    exact Z
  exact bound

#print axioms exact_profile_component_bounds
end
end HeterogeneousSure
end OrderValue
