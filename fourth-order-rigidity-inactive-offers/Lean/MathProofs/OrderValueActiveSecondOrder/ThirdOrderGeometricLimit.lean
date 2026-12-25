import MathProofs.OrderValueActiveSecondOrder.ThirdOrderExactScalar
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- A varying small loss per trial and an arbitrary growing integer
number of trials have the exponential limit determined by their product. -/
theorem power_small_loss_limit (k:ℕ→ℕ)(σ:ℕ→ℝ)(a:ℝ)
    (hk:Tendsto k atTop atTop)(hs:Tendsto (fun n=>(k n:ℝ)*σ n) atTop (𝓝 a))
    (base:∀ᶠ n in atTop,0≤1-σ n):
    Tendsto (fun n=>(1-σ n)^(k n)) atTop (𝓝 (Real.exp (-a))):=by
  apply tendsto_order.2
  constructor
  · intro l hl
    by_cases l0:l≤0
    · have δp:0<(1:ℝ):=by norm_num
      let δ:ℝ:=1
      have hh:l<Real.exp (-(a+δ)):=(l0.trans_lt (Real.exp_pos _))
      have L: Tendsto (fun n=>(1+(-(a+δ))/(k n:ℝ))^(k n)) atTop (𝓝 (Real.exp (-(a+δ)))):=
        (Real.tendsto_one_add_div_pow_exp (-(a+δ))).comp hk
      filter_upwards [L.eventually_const_lt hh,hs.eventually_lt_const (show a<a+δ by dsimp [δ];linarith),
        hk.eventually (eventually_gt_atTop (⌊|a+δ|⌋₊+2))] with n H S K
      have kp:0<(k n:ℝ):=by exact_mod_cast (show 0<k n by omega)
      have Ka:|a+δ|<(k n:ℝ):=by
        have I:=Nat.lt_floor_add_one |a+δ|
        have J:(⌊|a+δ|⌋₊:ℝ)+1<(k n:ℝ):=by exact_mod_cast (show ⌊|a+δ|⌋₊+1<k n by omega)
        exact I.trans J
      have lo:0≤1+(-(a+δ))/(k n:ℝ):=by
        rw [neg_div,←sub_eq_add_neg]
        apply sub_nonneg.mpr
        exact (div_le_one kp).mpr ((le_abs_self _).trans Ka.le)
      have cmp:1+(-(a+δ))/(k n:ℝ)≤1-σ n:=by
        have I:σ n<(a+δ)/(k n:ℝ):=(lt_div_iff₀ kp).mpr (by nlinarith only [S])
        rw [neg_div];linarith only [I]
      exact H.trans_le (pow_le_pow_left₀ lo cmp _)
    · have lp:0<l:=lt_of_not_ge l0
      have J:Real.log l< -a:=by simpa only [Real.log_exp] using Real.log_lt_log lp hl
      let δ:ℝ:=(-a-Real.log l)/2
      have δp:0<δ:=by dsimp [δ];linarith
      have hh:l<Real.exp (-(a+δ)):=by
        rw [←Real.exp_log lp]
        apply Real.exp_lt_exp.mpr
        dsimp [δ];linarith
      have L:Tendsto (fun n=>(1+(-(a+δ))/(k n:ℝ))^(k n)) atTop (𝓝 (Real.exp (-(a+δ)))):=
        (Real.tendsto_one_add_div_pow_exp (-(a+δ))).comp hk
      filter_upwards [L.eventually_const_lt hh,hs.eventually_lt_const (show a<a+δ by linarith),
        hk.eventually (eventually_gt_atTop (⌊|a+δ|⌋₊+2))] with n H S K
      have kp:0<(k n:ℝ):=by exact_mod_cast (show 0<k n by omega)
      have Ka:|a+δ|<(k n:ℝ):=by
        have I:=Nat.lt_floor_add_one |a+δ|
        have J:(⌊|a+δ|⌋₊:ℝ)+1<(k n:ℝ):=by exact_mod_cast (show ⌊|a+δ|⌋₊+1<k n by omega)
        exact I.trans J
      have lo:0≤1+(-(a+δ))/(k n:ℝ):=by
        rw [neg_div,←sub_eq_add_neg]
        apply sub_nonneg.mpr
        exact (div_le_one kp).mpr ((le_abs_self _).trans Ka.le)
      have cmp:1+(-(a+δ))/(k n:ℝ)≤1-σ n:=by
        have I:σ n<(a+δ)/(k n:ℝ):=(lt_div_iff₀ kp).mpr (by nlinarith only [S])
        rw [neg_div];linarith only [I]
      exact H.trans_le (pow_le_pow_left₀ lo cmp _)
  · intro u hu
    have up:0<u:=(Real.exp_pos _).trans hu
    have J: -a<Real.log u:=by simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hu
    let δ:ℝ:=(Real.log u+a)/2
    have δp:0<δ:=by dsimp [δ];linarith
    have hh:Real.exp (-(a-δ))<u:=by
      rw [←Real.exp_log up]
      apply Real.exp_lt_exp.mpr
      dsimp [δ];linarith
    have U:Tendsto (fun n=>(1+(-(a-δ))/(k n:ℝ))^(k n)) atTop (𝓝 (Real.exp (-(a-δ)))):=
      (Real.tendsto_one_add_div_pow_exp (-(a-δ))).comp hk
    filter_upwards [U.eventually_lt_const hh,hs.eventually_const_lt (show a-δ<a by linarith),
      hk.eventually (eventually_gt_atTop 0),base] with n H S K bn
    have kp:0<(k n:ℝ):=by exact_mod_cast K
    have cmp:1-σ n≤1+(-(a-δ))/(k n:ℝ):=by
      have I:(a-δ)/(k n:ℝ)<σ n:=(div_lt_iff₀ kp).mpr (by nlinarith only [S])
      rw [neg_div];linarith only [I]
    exact (pow_le_pow_left₀ bn cmp _).trans_lt H

/-- The mesoscopic sum of geometric deficits, normalized by the
mesoscopic scale. The zero-intensity case has its own continuous limit. -/
theorem geometric_transient_limit (w σ:ℕ→ℝ)(k:ℕ→ℕ)(L γ:ℝ)(Lp:0<L)(γn:0≤γ)
    (hw:Tendsto w atTop atTop)(hk:Tendsto (fun n=>(k n:ℝ)/w n) atTop (𝓝 L))
    (hσ:Tendsto (fun n=>w n*σ n) atTop (𝓝 γ))(σ01:∀ᶠ n in atTop,0≤σ n ∧ σ n≤1):
    Tendsto (fun n=>(∑ j∈range (k n),(1-σ n)^(j+1))/w n) atTop
      (𝓝 (if γ=0 then L else (1-Real.exp (-L*γ))/γ)):=by
  have W:Tendsto (fun n=>(w n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hw
  have wp:∀ᶠ n in atTop,0<w n:=hw.eventually (eventually_gt_atTop 0)
  have σ0:Tendsto σ atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>w n*σ n*(w n)⁻¹) atTop (𝓝 0) by simpa using hσ.mul W).congr'
    filter_upwards [wp] with n H
    field_simp [H.ne'] <;> ring
  have baseLim:Tendsto (fun n=>1-σ n) atTop (𝓝 (1:ℝ)):=by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub σ0
  have Kreal:Tendsto (fun n=>(k n:ℝ)) atTop atTop:=by
    apply (hw.atTop_mul_pos Lp hk).congr'
    filter_upwards [wp] with n H
    field_simp [H.ne'] <;> ring
  have K:Tendsto k atTop atTop:=by
    apply tendsto_atTop.2
    intro m
    filter_upwards [Kreal.eventually (eventually_ge_atTop (m:ℝ))] with n H
    exact_mod_cast H
  have prod:Tendsto (fun n=>(k n:ℝ)*σ n) atTop (𝓝 (L*γ)):=by
    apply (hk.mul hσ).congr'
    filter_upwards [wp] with n H
    field_simp [H.ne'] <;> ring
  have P:=power_small_loss_limit k σ (L*γ) K prod (σ01.mono fun _ H=>sub_nonneg.mpr H.2)
  by_cases γ0:γ=0
  · rw [if_pos γ0]
    have P1:Tendsto (fun n=>(1-σ n)^(k n)) atTop (𝓝 (1:ℝ)):=by simpa [γ0] using P
    have low:Tendsto (fun n=>(k n:ℝ)/w n*(1-σ n)^(k n)) atTop (𝓝 L):=by simpa using hk.mul P1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hk
    · filter_upwards [wp,σ01] with n wn H
      have E:(∑ j∈range (k n),(1-σ n)^(j+1))≥(k n:ℝ)*(1-σ n)^(k n):=by
        calc
          _≥∑ j∈range (k n),(1-σ n)^(k n):=sum_le_sum (fun j hj=>pow_le_pow_of_le_one (sub_nonneg.mpr H.2) (by linarith [H.1]) (by have J:=mem_range.mp hj;omega))
          _=_:=by simp [nsmul_eq_mul]
      have I:=div_le_div_of_nonneg_right E wn.le
      simpa only [mul_div_right_comm] using I
    · filter_upwards [wp,σ01] with n wn H
      apply div_le_div_of_nonneg_right _ wn.le
      calc
        _≤∑ j∈range (k n),(1:ℝ):=sum_le_sum (fun j hj=>pow_le_one₀ (sub_nonneg.mpr H.2) (by linarith [H.1]))
        _=_:=by simp
  · rw [if_neg γ0]
    have γp:0<γ:=lt_of_le_of_ne γn (Ne.symm γ0)
    have T:Tendsto (fun n=>(1-σ n)*(1-(1-σ n)^(k n))/(w n*σ n)) atTop (𝓝 ((1-Real.exp (-L*γ))/γ)):=by
      convert (baseLim.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub P)).div hσ γ0 using 1 <;> simp
    apply T.congr'
    filter_upwards [wp,hσ.eventually_const_lt γp] with n wn hn
    have σp:0<σ n:=(mul_pos_iff.mp hn).resolve_right (fun h=>not_lt_of_ge wn.le h.1) |>.2
    have I:=geom_sum_mul_neg (1-σ n) (k n)
    have E:1-(1-σ n)=σ n:=by ring
    rw [E] at I
    have J:(∑ j∈range (k n),(1-σ n)^j)=(1-(1-σ n)^(k n))/σ n:=(eq_div_iff σp.ne').mpr I
    simp only [pow_succ,←sum_mul,J]
    field_simp [wn.ne',σp.ne'] <;> ring

#print axioms geometric_transient_limit

#print axioms power_small_loss_limit
end
end HeterogeneousSure
end OrderValue
