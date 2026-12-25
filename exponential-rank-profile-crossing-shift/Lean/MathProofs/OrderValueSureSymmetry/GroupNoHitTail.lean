import MathProofs.OrderValueSureSymmetry.GroupExactReciprocal
import MathProofs.OrderValueSureSymmetry.MissCount
namespace OrderValue
namespace HeterogeneousSure
noncomputable section
set_option maxHeartbeats 1500000

theorem noHitLow_power_le (l n r:ℕ)(ln:l≤n)(rn:r≤n)(np:0<n):
    noHitLow l n r≤((l:ℝ)/(n:ℝ))^r:=by
  induction r with
  |zero=>simp [noHitLow]
  |succ r ih=>
    have rr:r<n:=by omega
    by_cases H:r≤l
    · have R:0<(n:ℝ)-(r:ℝ):=sub_pos.mpr (by exact_mod_cast rr)
      have L:0≤(l:ℝ)-(r:ℝ):=sub_nonneg.mpr (by exact_mod_cast H)
      have N:0<(n:ℝ):=by exact_mod_cast np
      have step:=chooseRatio_step n l r ln rr
      change ((n:ℝ)-(r:ℝ))*noHitLow l n (r+1)=((l:ℝ)-(r:ℝ))*noHitLow l n r at step
      have E:noHitLow l n (r+1)=((l:ℝ)-(r:ℝ))/((n:ℝ)-(r:ℝ))*noHitLow l n r:=by field_simp [R.ne'];linarith only [step]
      have J:((l:ℝ)-(r:ℝ))/((n:ℝ)-(r:ℝ))≤(l:ℝ)/(n:ℝ):=by
        apply (div_le_div_iff₀ R N).mpr
        have h:(l:ℝ)≤n:=by exact_mod_cast ln
        nlinarith only [mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg r)]
      have Q:0≤noHitLow l n r:=by unfold noHitLow;positivity
      rw [E,pow_succ]
      calc
        _≤((l:ℝ)/(n:ℝ))*noHitLow l n r:=mul_le_mul_of_nonneg_right J Q
        _≤((l:ℝ)/(n:ℝ))*((l:ℝ)/(n:ℝ))^r:=mul_le_mul_of_nonneg_left (ih rr.le) (by positivity)
        _=_:=by ring
    · rw [noHitLow,Nat.choose_eq_zero_of_lt (by omega:l<r+1),Nat.cast_zero,zero_div];positivity

theorem one_sub_pow_le_inverse_linear (x:ℝ)(x0:0≤x)(x1:x≤1)(r:ℕ):
    (1-x)^r≤1/(1+(r:ℝ)*x):=by
  have P:∀ n:ℕ,0<1+(n:ℝ)*x:=fun n=>by positivity
  induction r with
  |zero=>simp
  |succ r ih=>
    rw [pow_succ]
    have L:=mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr x1)
    apply L.trans
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_div_iff₀ (P r) (P (r+1))).mpr
    push_cast
    nlinarith only [sq_nonneg x,mul_nonneg (Nat.cast_nonneg r) (sq_nonneg x)]

theorem noHitLow_inverse_linear (l n r:ℕ)(ln:l≤n)(rn:r≤n)(np:0<n):
    noHitLow l n r≤1/(1+(r:ℝ)*(((n:ℝ)-(l:ℝ))/(n:ℝ))) :=by
  let x:ℝ:=((n:ℝ)-(l:ℝ))/(n:ℝ)
  have N:0<(n:ℝ):=by exact_mod_cast np
  have h:(l:ℝ)≤n:=by exact_mod_cast ln
  have x0:0≤x:=div_nonneg (sub_nonneg.mpr h) N.le
  have x1:x≤1:=(div_le_one N).mpr (by linarith only [show (0:ℝ)≤(l:ℝ) by positivity])
  have E:1-x=(l:ℝ)/(n:ℝ):=by dsimp [x];field_simp <;> ring
  have I:=one_sub_pow_le_inverse_linear x x0 x1 r
  rw [E] at I
  exact (noHitLow_power_le l n r ln rn np).trans I

#print axioms noHitLow_power_le
#print axioms one_sub_pow_le_inverse_linear
#print axioms noHitLow_inverse_linear
end
end HeterogeneousSure
end OrderValue
