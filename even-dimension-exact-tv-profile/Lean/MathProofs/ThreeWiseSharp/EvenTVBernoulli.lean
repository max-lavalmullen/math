import MathProofs.ThreeWiseSharp.EvenTVCalculus
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace EvenTVBalance
noncomputable section

theorem normalizedB_bounds (k r : ℕ) (hk : 0<k) (hr : 0<r) (v : ℝ)
    (hv : 0≤v) (hvr : v≤r) :
    1-v^2 ≤ (1+v/k)^k*(1-v/r)^r ∧ (1+v/k)^k*(1-v/r)^r ≤ 1 := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  let x := 1+v/(k:ℝ)
  let y := 1-v/(r:ℝ)
  have hx : 0<x := by dsimp [x]; linarith [div_nonneg hv hkR.le]
  have hy : 0≤y := sub_nonneg.mpr ((div_le_one hrR).mpr hvr)
  change 1-v^2 ≤ x^k*y^r ∧ x^k*y^r ≤ 1
  constructor
  · by_cases hv1 : v≤1
    · have hK := one_add_mul_le_pow (a:=v/(k:ℝ)) (by linarith [div_nonneg hv hkR.le]) k
      have hR := one_add_mul_le_pow (a:= -(v/(r:ℝ))) (by linarith [(div_le_one hrR).mpr hvr]) r
      have hK' : 1+v≤x^k := by simpa [x, mul_div_cancel₀ _ hkR.ne'] using hK
      have hR' : 1-v≤y^r := by
        rw [mul_neg, mul_div_cancel₀ _ hrR.ne',←sub_eq_add_neg,←sub_eq_add_neg] at hR
        exact hR
      have hh := mul_le_mul hK' hR' (sub_nonneg.mpr hv1) (pow_nonneg hx.le _)
      nlinarith only [hh]
    · have hv1' : 1≤v := le_of_not_ge hv1
      have hprod := mul_nonneg (pow_nonneg hx.le k) (pow_nonneg hy r)
      nlinarith only [hprod,mul_nonneg (sub_nonneg.mpr hv1') (show 0≤v+1 by linarith)]
  · rcases eq_or_lt_of_le hy with h|h
    · rw [←h,zero_pow hr.ne',mul_zero]; norm_num
    · have H : (k:ℝ)*Real.log x+(r:ℝ)*Real.log y≤0 := by
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hkR.le
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hrR.le
        have he1 : (k:ℝ)*(x-1)=v := by dsimp [x]; rw [add_sub_cancel_left,mul_div_cancel₀ _ hkR.ne']
        have he2 : (r:ℝ)*(y-1)=-v := by
          dsimp [y]
          rw [show 1 - v / (r:ℝ) - 1 = -(v/r) by ring,mul_neg,mul_div_cancel₀ _ hrR.ne']
        linarith only [h1,h2,he1,he2]
      have HH := Real.exp_le_exp.mpr H
      have ex {t : ℝ} (ht : 0<t) (j : ℕ) : Real.exp ((j:ℝ)*Real.log t)=t^j := by
        rw [mul_comm,←Real.rpow_def_of_pos ht,Real.rpow_natCast]
      simpa only [Real.exp_add,ex hx k,ex h r,Real.exp_zero] using HH

theorem normalizedA_ge_half (k r : ℕ) (hk : 0<k) (u : ℝ) (hu : 0≤u) (hu' : u≤1/2) :
    (1/2:ℝ)≤(1-u/k)^k*(1+u/r)^r := by
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hrR : (0:ℝ)≤r := by positivity
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hdiv : u/(k:ℝ)≤1 := (div_le_one hkR).mpr (by linarith)
  have hK := one_add_mul_le_pow (a:= -(u/(k:ℝ))) (by linarith) k
  rw [mul_neg,mul_div_cancel₀ _ hkR.ne',←sub_eq_add_neg,←sub_eq_add_neg] at hK
  have hR : (1:ℝ)≤(1+u/r)^r :=
    one_le_pow₀ (by linarith [div_nonneg hu hrR])
  have hKR := mul_le_mul hK hR zero_le_one (pow_nonneg (sub_nonneg.mpr hdiv) _)
  linarith

theorem uniform_complement_pow_ge_quarter (m : ℕ) (hm : 0<m) :
    (1/4:ℝ) ≤ (1-1/((2*m:ℕ):ℝ))^(2*m) := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hd : 0<((2*m:ℕ):ℝ) := by positivity
  have hx : (1:ℝ)/((2*m:ℕ):ℝ) ≤ 1 := (div_le_one hd).mpr
    (by exact_mod_cast (show 1≤2*m by omega))
  have hK := one_add_mul_le_pow (a:= -(1/((2*m:ℕ):ℝ))) (by linarith) m
  have hM : (m:ℝ)*(1/((2*m:ℕ):ℝ)) = 1/2 := by
    push_cast
    field_simp [hmR.ne'] <;> ring
  rw [mul_neg,hM,←sub_eq_add_neg,←sub_eq_add_neg] at hK
  have h : (1/2:ℝ)≤(1-1/((2*m:ℕ):ℝ))^m := by linarith only [hK]
  have E := pow_add (1-1/((2*m:ℕ):ℝ)) m m
  rw [←two_mul] at E
  rw [E]
  nlinarith only [h,mul_nonneg (sub_nonneg.mpr h)
    (show 0≤(1-1/((2*m:ℕ):ℝ))^m+1/2 by linarith)]

#print axioms normalizedB_bounds
#print axioms normalizedA_ge_half
#print axioms uniform_complement_pow_ge_quarter
end
end EvenTVBalance
