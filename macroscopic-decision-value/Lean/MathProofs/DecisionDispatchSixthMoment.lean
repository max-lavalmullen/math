import MathProofs.DecisionDispatchFourthMoment
import Mathlib.Data.Nat.Choose.Bounds
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Sixth moment growth, derived without an asymptotic normality assumption.
The loose numerical constant is sufficient to make IID rare-tail cost o(n^-2). -/
theorem iid_magnitude_sixth_bound (hn:0<Fintype.card J):
    iidMagnitudeMoment 6 J≤90*(Fintype.card J:ℝ)^3:=by
  let n:ℝ:=Fintype.card J
  have N:1≤n:=by dsimp [n];exact_mod_cast hn
  have H(x:J→Bool):(∑ i:J,bitSign (x i))^3=
      6*levelWalsh 3 x+(3*n-2)*(∑ i:J,bitSign (x i)):=by
    have A:=level_walsh_recurrence 0 x (Nat.zero_le _)
    have B:=level_walsh_recurrence 1 x hn
    rw [level_walsh_one,level_walsh_zero] at A
    rw [level_walsh_one] at B
    push_cast at A B
    dsimp [n]
    linear_combination (∑ i:J,bitSign (x i))*A+2*B
  have M:momentsUniform uniformFacts (fun (x:J→Bool) i=>x i) 6:=by
    intro S hs _
    exact walsh_uniform_zero _ hs
  have Q:=level_walsh_norm (J:=J) uniformFacts (fun (x:J→Bool) i=>x i) 6 3 uniform_facts_sum M (by decide)
  have S:=iid_magnitude_second (J:=J)
  unfold iidMagnitudeMoment factMagnitude at S
  simp_rw [sq_abs] at S
  have C:(Nat.choose (Fintype.card J) 3:ℝ)≤n^3:=by dsimp [n];exact_mod_cast Nat.choose_le_pow (Fintype.card J) 3
  have V:(3*n-2)^2≤9*n^2:=by nlinarith
  unfold iidMagnitudeMoment
  calc
    _≤∑ x:J→Bool,uniformFacts x*(72*(levelWalsh 3 x)^2+2*(3*n-2)^2*(∑ i:J,bitSign (x i))^2):=by
      apply sum_le_sum;intro x _
      apply mul_le_mul_of_nonneg_left _ (by unfold uniformFacts;positivity)
      unfold factMagnitude
      rw [show (|∑ i:J,bitSign (x i)|)^6=((∑ i:J,bitSign (x i))^3)^2 by rw [←pow_mul,show 3*2=6 by decide];exact Even.pow_abs (by decide) _]
      rw [H]
      nlinarith [sq_nonneg (6*levelWalsh 3 x-(3*n-2)*(∑ i:J,bitSign (x i)))]
    _=72*(Nat.choose (Fintype.card J) 3:ℝ)+2*(3*n-2)^2*n:=by
      simp_rw [mul_add,show ∀ x:J→Bool,uniformFacts x*(72*(levelWalsh 3 x)^2)=72*(uniformFacts x*(levelWalsh 3 x)^2) by intro;ring,show ∀ x:J→Bool,uniformFacts x*(2*(3*n-2)^2*(∑ i:J,bitSign (x i))^2)=2*(3*n-2)^2*(uniformFacts x*(∑ i:J,bitSign (x i))^2) by intro;ring]
      rw [sum_add_distrib,←mul_sum,←mul_sum,Q,S]
    _≤90*(Fintype.card J:ℝ)^3:=by
      change _≤90*n^3
      nlinarith [mul_le_mul_of_nonneg_right V (show 0≤n by linarith)]
#print axioms iid_magnitude_sixth_bound
end
end DecisionDispatch
