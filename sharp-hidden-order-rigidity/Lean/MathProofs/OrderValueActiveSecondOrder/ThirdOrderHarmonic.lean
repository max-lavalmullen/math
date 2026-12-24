import MathProofs.OrderValueSureSymmetry.GroupRefinedSum
import Mathlib.NumberTheory.Harmonic.Bounds
namespace OrderValue
namespace HeterogeneousSure
open Finset Filter Topology
noncomputable section

theorem tailHarmonic_eq (n:ℕ):tailHarmonic n=(harmonic (n+1):ℝ)-1:=by
  induction n with
  | zero=>norm_num [tailHarmonic,harmonic]
  | succ n ih=>
    rw [show tailHarmonic (n+1)=tailHarmonic n+1/((n:ℝ)+2) by simp [tailHarmonic,sum_range_succ],ih]
    rw [show n.succ+1=(n+1)+1 by omega,harmonic_succ (n+1),Rat.cast_add,Rat.cast_inv]
    push_cast
    ring

theorem tailHarmonic_le_log (n:ℕ):tailHarmonic n≤Real.log (n+1:ℕ):=by
  rw [tailHarmonic_eq]
  have H:=harmonic_le_one_add_log (n+1)
  linarith only [H]

theorem tailHarmonic_le_panel_log (m t:ℕ)(w:ℝ)(w1:1≤w)(hw:(m:ℝ)=w^4):
    tailHarmonic (m-t)≤Real.log (2*w^4):=by
  apply (tailHarmonic_le_log _).trans
  apply Real.log_le_log (by positivity)
  have H:((m-t:ℕ):ℝ)≤m:=by exact_mod_cast Nat.sub_le m t
  rw [hw] at H
  push_cast
  have P:1≤w^4:=by exact one_le_pow₀ w1
  linarith

theorem panel_log_ratio_limit : Tendsto (fun w:ℝ=>Real.log (2*w^4)/w) atTop (𝓝 0):=by
  have L:Tendsto (fun w:ℝ=>Real.log w/w) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have I:Tendsto (fun w:ℝ=>w⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have E:Tendsto (fun w:ℝ=>Real.log 2*w⁻¹+4*(Real.log w/w)) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=Real.log 2)).mul I).add ((tendsto_const_nhds (x:=(4:ℝ))).mul L)
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w wp
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ wp.ne'),Real.log_pow]
  ring

#print axioms tailHarmonic_eq
#print axioms tailHarmonic_le_log
#print axioms tailHarmonic_le_panel_log
#print axioms panel_log_ratio_limit
end
end HeterogeneousSure
end OrderValue
