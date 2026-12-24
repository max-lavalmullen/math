import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
namespace OrderValue
namespace HeterogeneousSure
open Filter Topology
noncomputable section

/-- The normalized rational denominator tends to one. Parameterizing the
horizon as z² avoids unnecessary square-root limit machinery. -/
theorem z_fourth_ratio_limit : Tendsto (fun z:ℝ=>z^4/((z^2+1)*(z^2+2))) atTop (𝓝 1):=by
  have I:Tendsto (fun z:ℝ=>z⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have I2:Tendsto (fun z:ℝ=>(z⁻¹)^2) atTop (𝓝 0):=by simpa using I.pow 2
  have D:Tendsto (fun z:ℝ=>(1+(z⁻¹)^2)*(1+2*(z⁻¹)^2)) atTop (𝓝 1):=by
    convert (tendsto_const_nhds.add I2).mul (tendsto_const_nhds.add (tendsto_const_nhds.mul I2)) using 1 <;> norm_num
  have H:Tendsto (fun z:ℝ=>1/((1+(z⁻¹)^2)*(1+2*(z⁻¹)^2))) atTop (𝓝 (1:ℝ)):=by
    have HC:Tendsto (fun z:ℝ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
    have I:=HC.div D (by norm_num: (1:ℝ)≠0)
    change Tendsto (fun z:ℝ=>1/((1+(z⁻¹)^2)*(1+2*(z⁻¹)^2))) atTop (𝓝 ((1:ℝ)/1)) at I
    simpa only [div_one] using I
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  field_simp [hz.ne'] <;> ring

/-- The scaled finite certificate is asymptotically at least every c
strictly below b/(5/2+1/(2a)), with a fixed positive split parameter. -/
theorem eventual_scaled_profile_bound (a b c:ℝ)(ha:1≤a)(hc:c<b/(5/2+1/(2*a))):
    ∀ᶠ z:ℝ in atTop,
      c≤z*min (1/5) (min ((z^2)^2/(15*a*((z^2+1)*(z^2+2))))
        (b*z^2*z/(((z^2+1)*(z^2+2))*(5/2+1/(2*a))))):=by
  let r (z:ℝ):=z^4/((z^2+1)*(z^2+2))
  have R:Tendsto r atTop (𝓝 1):=z_fourth_ratio_limit
  have a0:0<a:=by linarith
  have d0:0<(5/2+1/(2*a):ℝ):=by positivity
  have q0:0<(1/(15*a):ℝ):=by positivity
  have u:Tendsto (fun z:ℝ=>z*(1/5:ℝ)) atTop atTop:=
    tendsto_id.atTop_mul_pos (by norm_num) tendsto_const_nhds
  have q:Tendsto (fun z:ℝ=>r z/(15*a)) atTop (𝓝 (1/(15*a))):=R.div_const _
  have v:Tendsto (fun z:ℝ=>z*(r z/(15*a))) atTop atTop:=tendsto_id.atTop_mul_pos q0 q
  have w:Tendsto (fun z:ℝ=>b*r z/(5/2+1/(2*a))) atTop (𝓝 (b/(5/2+1/(2*a)))):=by
    simpa using (tendsto_const_nhds.mul R).div_const (5/2+1/(2*a))
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_atTop.1 u c),(tendsto_atTop.1 v c),w.eventually_const_le hc] with z hz U V W
  have zp:0<z:=by linarith
  rw [mul_min_of_nonneg _ _ zp.le,mul_min_of_nonneg _ _ zp.le]
  apply le_min U
  apply le_min
  · change c≤z*((z^2)^2/(15*a*((z^2+1)*(z^2+2))))
    convert V using 1
    dsimp [r];field_simp;ring
  · convert W using 1
    dsimp [r];field_simp;ring

/-- The threshold parameter can be chosen once for each strict target,
which yields the sharp limiting lower bound on the deficit. -/
theorem choose_second_order_split (b c:ℝ)(hb:0<b)(hc:c<2*b/5):
    ∃ a:ℝ,1≤a ∧ c<b/(5/2+1/(2*a)):=by
  by_cases h:c≤0
  · refine ⟨1,by norm_num,?_⟩
    exact lt_of_le_of_lt h (by positivity)
  · have cp:0<c:=lt_of_not_ge h
    let gap:ℝ:=b-5/2*c
    have gp:0<gap:=by dsimp [gap];linarith
    let a:ℝ:=1+c/(2*gap)
    have a1:1≤a:=by dsimp [a];linarith only [show 0≤c/(2*gap) by positivity]
    have a0:0<a:=by linarith
    refine ⟨a,a1,(lt_div_iff₀ (by positivity)).mpr ?_⟩
    have E: c/(2*a)<gap:=by
      apply (div_lt_iff₀ (by positivity)).mpr
      dsimp [a]
      have I:gap*(2*(1+c/(2*gap)))=2*gap+c:=by field_simp <;> ring
      rw [I];linarith
    have I:c*(5/2+1/(2*a))=5/2*c+c/(2*a):=by ring
    rw [I]
    dsimp [gap] at E
    linarith

/-- The uniform lower bound with the exact sharp second-order constant,
expressed using a square-root horizon z. -/
theorem universal_second_order_accuracy (η:ℝ)(ηp:0<η):
    ∃ a:ℝ,1≤a ∧ ∃ T:ℝ,1≤T ∧ ∀ z:ℝ,T≤z →
      2*Real.sqrt (2/5)/5-η≤z*min (1/5) (min ((z^2)^2/(15*a*((z^2+1)*(z^2+2))))
        (Real.sqrt (2/5)* z^2*z/(((z^2+1)*(z^2+2))*(5/2+1/(2*a))))):=by
  let b:=Real.sqrt (2/5)
  have bp:0<b:=Real.sqrt_pos.2 (by norm_num)
  obtain ⟨a,ha,ac⟩:=choose_second_order_split b (2*b/5-η) bp (by linarith)
  have E:=eventual_scaled_profile_bound a b (2*b/5-η) ha ac
  obtain ⟨T,HT⟩:=eventually_atTop.1 E
  refine ⟨a,ha,max 1 T,le_max_left _ _,?_⟩
  intro z hz
  exact HT z ((le_max_right _ _).trans hz)

#print axioms universal_second_order_accuracy

#print axioms choose_second_order_split

#print axioms z_fourth_ratio_limit
#print axioms eventual_scaled_profile_bound
end
end HeterogeneousSure
end OrderValue
