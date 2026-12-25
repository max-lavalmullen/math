import MathProofs.OrderValueActiveSecondOrder.ThirdOrderRefinedAlgebra
import Mathlib.Analysis.SpecialFunctions.Exp
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section
set_option maxHeartbeats 1500000

def mesoscopicIntegral (b γ L:ℝ):ℝ:=
  if γ=0 then L else (1-Real.exp (-b*γ*L))/(b*γ)

/-- Once the finite-population transient has been controlled, the
continuous scalar optimization has exactly the matching coefficient. -/
theorem exact_third_order_scalar (b γ l:ℝ)(bp:0<b)(b2:b^2=2/5)(γn:0≤γ)
    (bound:∀ lam:ℝ,0≤lam→lam<2/5→∀ L:ℝ,0<L→
      (1/2+lam/(2*b^2))*mesoscopicIntegral b γ L+(5*lam/2)*γ≤5/2*l):
    4/(5*Real.sqrt b)≤l:=by
  have γp:0<γ:=by
    rcases eq_or_lt_of_le γn with h|h
    · have E:=bound 0 (by norm_num) (by norm_num) (max 1 (5*l+1)) (by have J:=le_max_left 1 (5*l+1);linarith)
      rw [←h] at E
      norm_num [mesoscopicIntegral] at E
      have L:=le_max_right 1 (5*l+1)
      linarith only [L,E]
    · exact h
  have H (lam:ℝ)(lamn:0≤lam)(laml:lam<2/5):
      (1/2+lam/(2*b^2))/(b*γ)+(5*lam/2)*γ≤5/2*l:=by
    -- Rewrite as a negative constant times a variable tending to infinity.
    have Ex:Tendsto (fun L:ℝ=>Real.exp (-b*γ*L)) atTop (𝓝 0):=by
      have B:Tendsto (fun L:ℝ=>(b*γ)*L) atTop atTop:=(tendsto_const_mul_atTop_of_pos (mul_pos bp γp)).2 tendsto_id
      have N:=tendsto_neg_atTop_atBot.comp B
      exact (Real.tendsto_exp_atBot.comp N).congr (fun _=>by simp [Function.comp_def] <;> ring)
    have I:Tendsto (fun L:ℝ=>mesoscopicIntegral b γ L) atTop (𝓝 (1/(b*γ))) :=by
      unfold mesoscopicIntegral
      simp only [γp.ne',if_false]
      convert ((tendsto_const_nhds (x:=(1:ℝ))).sub Ex).div_const (b*γ) using 1 <;> norm_num
    have T:Tendsto (fun L:ℝ=>(1/2+lam/(2*b^2))*mesoscopicIntegral b γ L+(5*lam/2)*γ) atTop (𝓝 ((1/2+lam/(2*b^2))/(b*γ)+(5*lam/2)*γ)):=by
      convert (((tendsto_const_nhds (x:=1/2+lam/(2*b^2))).mul I).add tendsto_const_nhds) using 1 <;> ring
    exact le_of_tendsto T (by filter_upwards [eventually_gt_atTop (0:ℝ)] with L lp;exact bound lam lamn laml L lp)
  have Λ:Tendsto (fun n:ℕ=>(2/5:ℝ)-(2/5)/((n:ℝ)+1)) atTop (𝓝 (2/5:ℝ)):=by
    have N:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=by
      apply tendsto_atTop.2
      intro r
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop r)] with n hn
      linarith
    have I:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp N
    convert (tendsto_const_nhds (x:=(2/5:ℝ))).sub ((tendsto_const_nhds (x:=(2/5:ℝ))).mul I) using 1 <;> simp [div_eq_mul_inv]
  let lam (n:ℕ):ℝ:=(2/5)-(2/5)/((n:ℝ)+1)
  have Hn:∀ n:ℕ,(1/2+lam n/(2*b^2))/(b*γ)+(5*lam n/2)*γ≤5/2*l:=by
    intro n
    apply H
    · dsimp [lam];apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [show 0≤(n:ℝ) by positivity]
    · dsimp [lam];linarith [show 0<(2/5:ℝ)/((n:ℝ)+1) by positivity]
  have Lim:Tendsto (fun n=>(1/2+lam n/(2*b^2))/(b*γ)+(5*lam n/2)*γ) atTop
      (𝓝 ((1/2+(2/5)/(2*b^2))/(b*γ)+(5*(2/5)/2)*γ)):=by
    exact ((tendsto_const_nhds.add (Λ.div_const (2*b^2))).div_const (b*γ)).add ((tendsto_const_nhds.mul Λ).div_const 2 |>.mul tendsto_const_nhds)
  have End:=le_of_tendsto Lim (Eventually.of_forall Hn)
  rw [b2] at End
  norm_num at End
  let s:=Real.sqrt b
  have sp:0<s:=Real.sqrt_pos.2 bp
  have s2:s^2=b:=Real.sq_sqrt bp.le
  have AM:2/s≤γ+1/(b*γ):=by
    rw [←s2]
    apply (mul_le_mul_right (show 0<s^2*γ by positivity)).mp
    have I:2/s*(s^2*γ)=2*s*γ:=by field_simp;ring
    have J:(γ+1/(s^2*γ))*(s^2*γ)=s^2*γ^2+1:=by field_simp;ring
    rw [I,J]
    nlinarith only [sq_nonneg (s*γ-1)]
  have U:=AM.trans (by simpa [div_eq_mul_inv,mul_comm,add_comm] using End : γ+1/(b*γ)≤5/2*l)
  change 4/(5*s)≤l
  linarith only [U,show 4/(5*s)=(2/5)*(2/s) by ring]

#print axioms exact_third_order_scalar
end
end HeterogeneousSure
end OrderValue
