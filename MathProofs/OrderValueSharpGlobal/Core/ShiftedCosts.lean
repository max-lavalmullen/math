import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathProofs.OrderValueSharpGlobal.Core.QuantitativeMargin

namespace OrderValue
open scoped BigOperators

theorem shifted_slope_endpoint {c s x lo hi lam : ℝ}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hx : 0 ≤ x) (hc : c ≤ s*x) :
    c+lam*x ≤ max ((s+lam)*lo) ((s+lam)*hi) := by
  have h : c+lam*x ≤ (s+lam)*x := by linarith only [hc,show (s+lam)*x=s*x+lam*x by ring]
  apply h.trans
  rcases le_total 0 (s+lam) with t | t
  · exact (mul_le_mul_of_nonneg_left hhi t).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hlo t).trans (le_max_left _ _)

theorem sum_shifted_costs {n : ℕ} (c s x lo hi : Fin n → ℝ) (lam : ℝ)
    (hlo : ∀ i,lo i ≤ x i) (hhi : ∀ i,x i ≤ hi i) (hx : ∀ i,0 ≤ x i)
    (hc : ∀ i,c i ≤ s i*x i) :
    (∑ i,c i)+lam*(∑ i,x i) ≤
      ∑ i,max ((s i+lam)*lo i) ((s i+lam)*hi i) := by
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => shifted_slope_endpoint (hlo i) (hhi i) (hx i) (hc i)

theorem targetK_gt_six_gaps :
    (1769950275:ℝ)/10^10 + (6:ℝ)/2^40 < targetK := by
  let q : ℝ := (200-217*((1769950275:ℝ)/10^10+(6:ℝ)/2^40))/16
  have hq : 0<q := by norm_num [q]
  have hs : Real.sqrt 102 < q := (Real.sqrt_lt' hq).2 (by norm_num [q])
  unfold targetK
  dsimp [q] at hs
  linarith only [hs]

theorem numeric_six_penalties {H J u : ℝ}
    (hH : 1 ≤ 3*H) (hu : u ≤ 6)
    (cert : J-3*((1769950275:ℝ)/10^10)*H ≤ 0) :
    J-3*targetK*H ≤ -((1:ℝ)/2^40)*u := by
  have ha : (6:ℝ)/2^40 ≤ targetK-(1769950275:ℝ)/10^10 := by
    linarith only [targetK_gt_six_gaps]
  have hb := mul_le_mul_of_nonneg_right ha (show 0≤3*H by linarith only [hH])
  have hc := mul_le_mul_of_nonneg_left hH (show (0:ℝ)≤6/2^40 by norm_num)
  have hd := mul_le_mul_of_nonneg_left hu (show (0:ℝ)≤1/2^40 by norm_num)
  linarith only [cert,hb,hc,hd,show (targetK-(1769950275:ℝ)/10^10)*(3*H)=
    3*targetK*H-3*((1769950275:ℝ)/10^10)*H by ring]

#print axioms shifted_slope_endpoint
#print axioms sum_shifted_costs
#print axioms targetK_gt_six_gaps
#print axioms numeric_six_penalties
end OrderValue
