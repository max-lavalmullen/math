import MathProofs.DecisionDispatchPersuasionBudget
namespace DecisionDispatch
open Finset
noncomputable section
/-- The uniform bounded test profile required by weighted spectral
approximation. The factor p rescales the odd positive charge into [0,1]. -/
def persuasionOddTest (p c:ℝ) (m:ℕ) (x:ℝ):ℝ:=
  if c<x then ((x-c)/x)^m*(p+x) else 0

theorem persuasion_odd_test_bounds (p c:ℝ) (m:ℕ) (hp:0<p) (hc:0<c) (x:ℝ)
    (xu:x≤1-p):
    0≤persuasionOddTest p c m x ∧ persuasionOddTest p c m x≤1:=by
  unfold persuasionOddTest
  split
  next H =>
    have X:0<x:=hc.trans H
    have R:0≤(x-c)/x:=div_nonneg (sub_nonneg.mpr H.le) X.le
    have K:(x-c)/x≤1:=(div_le_iff₀ X).2 (by linarith)
    have P:0≤p+x:=by positivity
    exact ⟨mul_nonneg (pow_nonneg R _) P,
      (mul_le_mul_of_nonneg_right (pow_le_one₀ R K) P).trans (by linarith)⟩
  next H => norm_num

theorem persuasion_odd_test_local (p c:ℝ) (m:ℕ) (x:ℝ) (h:|x|<c):
    persuasionOddTest p c m x=0:=by
  unfold persuasionOddTest
  rw [if_neg (by linarith [le_abs_self x])]

theorem persuasion_odd_test_charge (p c:ℝ) (m:ℕ) (hp:0<p) (hc:0<c)
    (hm:0 < m) (x:ℝ):
    x^m*persuasionOddTest p c m x =
      p*((max 0 (x-c))^m*(1+max c x/p)):=by
  unfold persuasionOddTest
  split
  next H =>
    rw [max_eq_right (sub_nonneg.mpr H.le),max_eq_right H.le,div_pow]
    have X:0<x:=hc.trans H
    field_simp [ne_of_gt X,ne_of_gt hp]
    <;> ring
  next H =>
    have h:x≤c:=le_of_not_gt H
    rw [max_eq_left (sub_nonpos.mpr h),zero_pow (ne_of_gt hm)]
    ring
#print axioms persuasion_odd_test_bounds
#print axioms persuasion_odd_test_local
#print axioms persuasion_odd_test_charge
end
end DecisionDispatch
