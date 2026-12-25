import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic
namespace MathProofs.CorrelationGapBlock
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- A finite quantitative bound on the classical product retention,
with the sharp leading 1/(2 e m) correction. -/
theorem finite_product_rate (m:ℕ)(hm:1<m):
    1-(1-1/(m:ℝ))^m≤1-Real.exp (-1)+
      Real.exp (-1)*(1/(2*(m:ℝ))+1/((m:ℝ)*((m:ℝ)-1))):=by
  let x:ℝ:=1/(m:ℝ)
  let a:ℝ:=1/(2*(m:ℝ))+1/((m:ℝ)*((m:ℝ)-1))
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have m1:1<(m:ℝ):=by exact_mod_cast hm
  have x0:0<x:=by positivity
  have x1:x<1:=(div_lt_one mp).mpr m1
  have rem:|x+x^2/2+Real.log (1-x)|≤x^3/(1-x):=by
    convert Real.abs_log_sub_add_sum_range_le (show |x|<1 by rwa [abs_of_pos x0]) 2 using 1 <;> norm_num [sum_range_succ,abs_of_pos x0]
  have logL: -x-x^2/2-x^3/(1-x)≤Real.log (1-x):=by
    have H:-(x^3/(1-x))≤x+x^2/2+Real.log (1-x):=(abs_le.mp rem).1
    linarith
  have H:=mul_le_mul_of_nonneg_left logL mp.le
  have E:(m:ℝ)*(-x-x^2/2-x^3/(1-x))= -1-a:=by
    dsimp [x,a]
    have Q:(1-1/(m:ℝ))≠0:=(sub_pos.mpr x1).ne'
    have V:(m:ℝ)-1≠0:=ne_of_gt (sub_pos.mpr m1)
    field_simp [mp.ne',V,Q] <;> ring
  rw [E] at H
  have J:=Real.exp_le_exp.mpr H
  rw [Real.exp_nat_mul,Real.exp_log (sub_pos.mpr x1)] at J
  have K:Real.exp (-1)*(1-a)≤Real.exp (-1-a):=by
    rw [show -1-a=(-1)+(-a) by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith only [Real.add_one_le_exp (-a)]
  dsimp [x,a] at *
  linarith only [J,K]

theorem finite_block_rate (m l:ℕ)(hm:1<m)(hl:0<l):
    1-(1-1/(m:ℝ))^m+((m:ℝ)-1)^2/(2*(m:ℝ)^2*(l:ℝ))≤
      1-Real.exp (-1)+Real.exp (-1)*(1/(2*(m:ℝ))+1/((m:ℝ)*((m:ℝ)-1)))+
      1/(2*(l:ℝ)):=by
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have m1:1<(m:ℝ):=by exact_mod_cast hm
  have lp:0<(l:ℝ):=by exact_mod_cast hl
  have E:((m:ℝ)-1)^2/(2*(m:ℝ)^2*(l:ℝ))≤1/(2*(l:ℝ)):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H:=sq_le_sq.mpr (show |(m:ℝ)-1|≤|(m:ℝ)| by rw [abs_of_nonneg (by linarith),abs_of_pos mp];linarith)
    nlinarith only [mul_le_mul_of_nonneg_right H (show 0≤2*(l:ℝ) by positivity)]
  exact add_le_add (finite_product_rate m hm) E

/-- Exact limiting product value and vanishing block variance error along
every sequence of rectangular block counts and sizes tending to infinity. -/
theorem block_bounds_limit (m l:ℕ→ℕ)(M:Tendsto m atTop atTop)(L:Tendsto l atTop atTop):
    Tendsto (fun n=>1-(1-1/(m n:ℝ))^(m n)) atTop (𝓝 (1-Real.exp (-1))) ∧
    Tendsto (fun n=>1-(1-1/(m n:ℝ))^(m n)+((m n:ℝ)-1)^2/(2*(m n:ℝ)^2*(l n:ℝ))) atTop (𝓝 (1-Real.exp (-1))):=by
  have P:Tendsto (fun n=>(1-1/(m n:ℝ))^(m n)) atTop (𝓝 (Real.exp (-1))):=by
    apply ((Real.tendsto_one_add_div_pow_exp (-1)).comp M).congr
    intro n
    change (1+(-1:ℝ)/(m n:ℝ))^(m n)=(1-1/(m n:ℝ))^(m n)
    rw [neg_div,sub_eq_add_neg]
  have G:= (tendsto_const_nhds (x:=(1:ℝ))).sub P
  refine ⟨G,?_⟩
  have I:Tendsto (fun n=>(m n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp M)
  have J:Tendsto (fun n=>(l n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp L)
  have E:Tendsto (fun n=>((m n:ℝ)-1)^2/(2*(m n:ℝ)^2*(l n:ℝ))) atTop (𝓝 0):=by
    apply (show Tendsto (fun n=>(1-(m n:ℝ)⁻¹)^2*((l n:ℝ)⁻¹/2)) atTop (𝓝 0) by
      simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub I).pow 2).mul (J.div_const 2)).congr'
    filter_upwards [M.eventually_gt_atTop 0,L.eventually_gt_atTop 0] with n H K
    have mp:0<(m n:ℝ):=by exact_mod_cast H
    have lp:0<(l n:ℝ):=by exact_mod_cast K
    field_simp [mp.ne',lp.ne'] <;> ring <;> simp
  simpa using G.add E

#print axioms finite_product_rate
#print axioms finite_block_rate
#print axioms block_bounds_limit
end
end MathProofs.CorrelationGapBlock
