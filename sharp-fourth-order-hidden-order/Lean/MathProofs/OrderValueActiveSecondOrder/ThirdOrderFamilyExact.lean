import MathProofs.OrderValueActiveSecondOrder.ThirdOrderProfileLimits
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderMidRank
import MathProofs.OrderValueActiveSecondOrder.ThirdOrderBudgetLimit
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem exact_any_data_family (m:ℕ → ℕ)(z w δ lam:ℕ → ℝ)(b K l:ℝ)
    (Q:∀ n,ExactThirdOrderData (m n) (z n) b (δ n) K (lam n))
    (bp:0<b)(b2:b^2=2/5)
    (hw:Tendsto w atTop atTop)
    (hm:∀ᶠ n in atTop,w n^2=z n ∧ z n^2=(m n:ℝ))
    (hlam:Tendsto lam atTop (𝓝 (2/5)))
    (hδ:Tendsto δ atTop (𝓝 (2*b/5)))
    (hl:Tendsto (fun n=>w n*(δ n-2*b/5)) atTop (𝓝 l)):
    4/(5*Real.sqrt b) ≤ l:=by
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
  have lp:∀ᶠ n in atTop,1/5 ≤ lam n:=(hlam.eventually_const_lt (show (1/5:ℝ)<2/5 by norm_num)).mono fun _ H=>H.le
  let t (n:ℕ):ℕ:=(Q n).t
  have ht:Tendsto (fun n=>(t n:ℝ)/z n) atTop (𝓝 b):=by
    apply crossing_scale_limit _ S b bp hS0
    filter_upwards [zp,lp] with n J L
    have tp:0<(t n:ℝ):=by exact_mod_cast (show 0<t n by exact (Q n).tpos)
    have A:0 ≤ (Q n).A/z n:=div_nonneg (Q n).An J.le
    have B:0 ≤ lam n*z n*(Q n).q:=mul_nonneg (mul_nonneg (by linarith) J.le) (Q n).qn
    have D:0 ≤ lam n*((Q n).D/z n^3):=mul_nonneg (by linarith) (div_nonneg (Q n).Dn (pow_nonneg J.le _))
    exact ⟨div_pos tp J,by have H:=(Q n).bound;change _ ≤ S n at H;linarith only [H,A,B,D]⟩
  have ranks:=eventual_midpoint m w z t b hw hm ht
  let V:=max 1 (5/2*l+1)
  have Vp:0<V:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have VL:5/2*l<V:=by linarith [le_max_right 1 (5/2*l+1)]
  have YB:∀ᶠ n in atTop,w n^3*(Q n).Y∈Set.Icc (0:ℝ) (2*V):=by
    filter_upwards [wp,zp,hm,lp,hS.eventually_lt_const VL,ranks] with n H J M L B R
    obtain ⟨r,tr,rm,tail,rat⟩:=R
    have E:=finite_exact_rate_bounds (m n) (z n) (w n) b (δ n) K (lam n) V (Q n) H J M.1 M.2 L Vp.le B.le r tr rm tail rat
    exact ⟨E.1,E.2.1⟩
  obtain ⟨γ,γI,φ,φm,φL⟩:=isCompact_Icc.tendsto_subseq' YB.frequently
  have φT:Tendsto φ atTop atTop:=φm.tendsto_atTop
  exact exact_profile_limit (m∘φ) (z∘φ) (w∘φ) (δ∘φ) (lam∘φ) b K l γ (fun n=>Q (φ n))
    bp b2 γI.1 (hw.comp φT) (φT.eventually hm) (hlam.comp φT) (hS.comp φT) (ht.comp φT)
    φL (φT.eventually ranks)

#print axioms exact_any_data_family
end
end HeterogeneousSure
end OrderValue
