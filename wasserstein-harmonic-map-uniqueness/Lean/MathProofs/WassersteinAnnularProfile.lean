import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! A scale-invariant inverse-power barrier: nonnegative outside the
exterior ball, at least one before the cutoff annulus, and strictly
contracting on the next smaller ball. -/
open Metric
namespace WassersteinHarmonicMapUniqueness
noncomputable section

def annularProfile (m : ℕ) (a b s : ℝ) : ℝ :=
  (1 - (a/s)^m) / (1 - (a/b)^m)

theorem annularProfile_denom_pos {m : ℕ} (hm : m ≠ 0) {a b : ℝ}
    (a0 : 0 < a) (ab : a < b) : 0 < 1-(a/b)^m := by
  have b0 := a0.trans ab
  have q : a/b < 1 := (div_lt_iff₀ b0).2 (by simpa only [one_mul] using ab)
  have p := pow_lt_pow_left₀ q (div_nonneg a0.le b0.le) hm
  simpa only [one_pow,sub_pos] using p

theorem annularProfile_mono {m : ℕ} (hm : m ≠ 0) {a b s t : ℝ}
    (a0 : 0 < a) (ab : a < b) (s0 : 0 < s) (st : s ≤ t) :
    annularProfile m a b s ≤ annularProfile m a b t := by
  have q : a/t ≤ a/s := div_le_div_of_nonneg_left a0.le s0 st
  have p := pow_le_pow_left₀ (div_nonneg a0.le (s0.trans_le st).le) q m
  exact div_le_div_of_nonneg_right (sub_le_sub_left p _) (annularProfile_denom_pos hm a0 ab).le

theorem annularProfile_strict {m : ℕ} (hm : m ≠ 0) {a b s t : ℝ}
    (a0 : 0 < a) (ab : a < b) (s0 : 0 < s) (st : s < t) :
    annularProfile m a b s < annularProfile m a b t := by
  have q : a/t < a/s := div_lt_div_of_pos_left a0 s0 st
  have p := pow_lt_pow_left₀ q (div_nonneg a0.le (s0.trans st).le) hm
  exact div_lt_div_of_pos_right (sub_lt_sub_left p _) (annularProfile_denom_pos hm a0 ab)

theorem annularProfile_at_inner {m : ℕ} {a b : ℝ} (a0 : 0 < a) :
    annularProfile m a b a = 0 := by simp [annularProfile,a0.ne']

theorem annularProfile_at_outer {m : ℕ} (hm : m ≠ 0) {a b : ℝ} (a0 : 0 < a) (ab : a < b) :
    annularProfile m a b b = 1 := by
  exact div_self (annularProfile_denom_pos hm a0 ab).ne'

def inversePowerBarrier {E : Type*} [PseudoMetricSpace E]
    (m : ℕ) (θ r : ℝ) (z x : E) : ℝ :=
  annularProfile m (θ^2) ((3/8:ℝ)^2) ((dist x z/r)^2)

theorem inversePowerBarrier_annular_bounds {E : Type*} [PseudoMetricSpace E]
    {m : ℕ} (hm : m ≠ 0) {θ : ℝ} (hθ : 0 < θ) (θmax : θ ≤ 1/16) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {r : ℝ} (hr : 0 < r) {z y : E}
      (zy : dist z y ≤ r/8),
      (∀ x : E, θ*r ≤ dist x z → 0 ≤ inversePowerBarrier m θ r z x) ∧
      (∀ x : E, r/2 ≤ dist x y → 1 ≤ inversePowerBarrier m θ r z x) ∧
      (∀ x : E, θ*r ≤ dist x z → dist x y ≤ r/8 → inversePowerBarrier m θ r z x ≤ ρ) := by
  have a0 : 0 < θ^2 := by positivity
  have c0 : 0 < (1/4:ℝ)^2 := by norm_num
  have ac : θ^2 < (1/4:ℝ)^2 := by
    apply pow_lt_pow_left₀ ((show θ < 1/4 by linarith)) hθ.le (by decide)
  have cb : (1/4:ℝ)^2 < (3/8:ℝ)^2 := by norm_num
  have ab := ac.trans cb
  let ρ := annularProfile m (θ^2) ((3/8:ℝ)^2) ((1/4:ℝ)^2)
  have ρ0 := annularProfile_strict hm a0 ab a0 ac
  rw [annularProfile_at_inner a0] at ρ0
  have ρ1 := annularProfile_strict hm a0 ab c0 cb
  rw [annularProfile_at_outer hm a0 ab] at ρ1
  refine ⟨ρ,⟨ρ0,ρ1⟩,?_⟩
  intro r hr z y zy
  have yz : dist y z ≤ r/8 := by rwa [dist_comm]
  have low (x : E) (h : θ*r ≤ dist x z) : θ^2 ≤ (dist x z/r)^2 :=
    pow_le_pow_left₀ hθ.le ((le_div_iff₀ hr).2 h) _
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact (annularProfile_at_inner (m:=m) (b:=(3/8:ℝ)^2) a0).symm.le.trans
      (annularProfile_mono hm a0 ab a0 (low x hx))
  · intro x hx
    have dx : (3/8:ℝ)*r ≤ dist x z := by linarith [dist_triangle x z y]
    have q := pow_le_pow_left₀ (show 0 ≤ (3/8:ℝ) by norm_num) ((le_div_iff₀ hr).2 dx) 2
    exact (annularProfile_at_outer hm a0 ab).symm.le.trans
      (annularProfile_mono hm a0 ab (by norm_num) q)
  · intro x hx hxy
    have dx : dist x z ≤ (1/4:ℝ)*r := by linarith [dist_triangle x y z]
    have q := pow_le_pow_left₀ (div_nonneg dist_nonneg hr.le) ((div_le_iff₀ hr).2 dx) 2
    exact annularProfile_mono hm a0 ab (a0.trans_le (low x hx)) q

#print axioms annularProfile_mono
#print axioms annularProfile_strict
#print axioms inversePowerBarrier_annular_bounds
end
end WassersteinHarmonicMapUniqueness
