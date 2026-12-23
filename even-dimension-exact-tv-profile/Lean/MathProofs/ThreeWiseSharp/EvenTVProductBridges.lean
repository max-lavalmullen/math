import MathProofs.ThreeWiseSharp.EvenTVOddsLink
import MathProofs.ThreeWiseSharp.SixEightProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Pow

namespace EvenTVBalance
noncomputable section

def physA (n k : ℕ) (l : ℝ) : ℝ :=
  let a := 1/(n:ℝ)
  (1-a-l/k)^k*(1-a+l/(n-k:ℕ))^(n-k)

def physB (n k : ℕ) (l : ℝ) : ℝ :=
  let a := 1/(n:ℝ)
  (a+l/k)^k*(a-l/(n-k:ℕ))^(n-k)

theorem branch_def (n k : ℕ) (l : ℝ) :
    branchScore n k l=1-physA n k l+physB n k l := by
  simp only [branchScore,physA,physB,sub_add_eq_sub_sub,sub_sub_eq_add_sub]
  ring

theorem exp_nat_log {t : ℝ} (h : 0<t) (n : ℕ) : Real.exp ((n:ℝ)*Real.log t)=t^n := by
  rw [mul_comm,←Real.rpow_def_of_pos h,Real.rpow_natCast]

theorem physA_normal (n k : ℕ) (hk : k≤n) (hb : 1-1/(n:ℝ)≠0) (l : ℝ) :
    let b := (1:ℝ)-1/(n:ℝ)
    let u := l/b
    physA n k l=b^n*((1-u/k)^k*(1+u/(n-k:ℕ))^(n-k)) := by
  dsimp only
  let b := 1-1/(n:ℝ)
  let u := l/b
  change (b-l/k)^k*(b+l/(n-k:ℕ))^(n-k)=b^n*((1-u/k)^k*(1+u/(n-k:ℕ))^(n-k))
  have h₁ : b-l/k=b*(1-u/k) := by
    unfold u
    rw [mul_sub,mul_one,div_div]
    congr 1
    rw [←div_div,←mul_div_assoc]
    have H : b*(l/b)=l := by
      rw [←mul_div_assoc]
      exact mul_div_cancel_left₀ _ (show b≠0 from hb)
    rw [H]
  have h₂ : b+l/(n-k:ℕ)=b*(1+u/(n-k:ℕ)) := by
    unfold u
    rw [mul_add,mul_one,div_div]
    congr 1
    rw [←div_div,←mul_div_assoc]
    have H : b*(l/b)=l := by
      rw [←mul_div_assoc]
      exact mul_div_cancel_left₀ _ (show b≠0 from hb)
    rw [H]
  rw [h₁,h₂,mul_pow,mul_pow]
  have he : b^n=b^k*b^(n-k) := by rw [←pow_add,show k+(n-k)=n by omega]
  rw [he]
  ring

theorem physB_normal (n k : ℕ) (hk : k≤n) (ha : 1/(n:ℝ)≠0) (l : ℝ) :
    let a := 1/(n:ℝ)
    let v := l/a
    physB n k l=a^n*((1+v/k)^k*(1-v/(n-k:ℕ))^(n-k)) := by
  dsimp only
  let a := 1/(n:ℝ)
  let v := l/a
  change (a+l/k)^k*(a-l/(n-k:ℕ))^(n-k)=a^n*((1+v/k)^k*(1-v/(n-k:ℕ))^(n-k))
  have h₁ : a+l/k=a*(1+v/k) := by
    unfold v
    rw [mul_add,mul_one,div_div]
    congr 1
    rw [←div_div,←mul_div_assoc]
    have H : a*(l/a)=l := by
      rw [←mul_div_assoc]
      exact mul_div_cancel_left₀ _ (show a≠0 from ha)
    rw [H]
  have h₂ : a-l/(n-k:ℕ)=a*(1-v/(n-k:ℕ)) := by
    unfold v
    rw [mul_sub,mul_one,div_div]
    congr 1
    rw [←div_div,←mul_div_assoc]
    have H : a*(l/a)=l := by
      rw [←mul_div_assoc]
      exact mul_div_cancel_left₀ _ (show a≠0 from ha)
    rw [H]
  rw [h₁,h₂,mul_pow,mul_pow]
  have he : a^n=a^k*a^(n-k) := by rw [←pow_add,show k+(n-k)=n by omega]
  rw [he]
  ring

theorem expBranchA_eq_physA (n k : ℕ) (hk₀ : 1≤k) (hk : k<n)
    (l : ℝ) (h₀ : 0≤l) (h₁ : l<1-1/(n:ℝ)) :
    expBranchA n l k=physA n k l := by
  let b := 1-1/(n:ℝ)
  let u := l/b
  have hb : 0 < b := h₀.trans_lt h₁
  have hu : 0 ≤ u := div_nonneg h₀ hb.le
  have hkR : 1≤(k:ℝ) := by exact_mod_cast hk₀
  have hK : 0 < (k:ℝ) := by linarith
  have hr : 0<((n-k:ℕ):ℝ) := by exact_mod_cast (show 0<n-k by omega)
  have hu1 : u<k := ((div_lt_one hb).mpr h₁).trans_le hkR
  have hp : 0<1-u/k := sub_pos.mpr ((div_lt_one hK).mpr hu1)
  have hq : 0<1+u/(n-k:ℕ) := by linarith [div_nonneg hu hr.le]
  have eq := physA_normal n k hk.le hb.ne' l
  rw [eq]
  unfold expBranchA logA scaledLog
  rw [←Nat.cast_sub hk.le]
  change b^n*Real.exp ((k:ℝ)*Real.log (1+(-u)/k)+((n-k:ℕ):ℝ)*Real.log (1+u/(n-k:ℕ)))=_
  rw [neg_div,←sub_eq_add_neg,Real.exp_add,exp_nat_log hp k,exp_nat_log hq (n-k)]

theorem expBranchB_eq_physB (n k : ℕ) (hk₀ : 1≤k) (hk : k<n)
    (l : ℝ) (h₀ : 0≤l) (h₁ : l<((n-k:ℕ):ℝ)/n) :
    expBranchB n l k=physB n k l := by
  let a := 1/(n:ℝ)
  let v := l/a
  have ha : 0<a := one_div_pos.mpr (by exact_mod_cast (show 0<n by omega))
  have hv : 0≤v := div_nonneg h₀ ha.le
  have hK : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hr : 0<((n-k:ℕ):ℝ) := by exact_mod_cast (show 0<n-k by omega)
  have hvr : v < (n-k:ℕ) := (div_lt_iff₀ ha).mpr (by simpa [a,mul_one_div] using h₁)
  have hp : 0<1+v/k := by linarith [div_nonneg hv hK.le]
  have hq : 0<1-v/(n-k:ℕ) := sub_pos.mpr ((div_lt_one hr).mpr hvr)
  have eq := physB_normal n k hk.le ha.ne' l
  rw [eq]
  unfold expBranchB logB scaledLog
  rw [←Nat.cast_sub hk.le]
  change a^n*Real.exp ((k:ℝ)*Real.log (1+v/k)+((n-k:ℕ):ℝ)*Real.log (1+(-v)/(n-k:ℕ)))=_
  rw [neg_div,←sub_eq_add_neg,Real.exp_add,exp_nat_log hp k,exp_nat_log hq (n-k)]

#print axioms branch_def
#print axioms physA_normal
#print axioms expBranchA_eq_physA
#print axioms expBranchB_eq_physB
end
end EvenTVBalance
