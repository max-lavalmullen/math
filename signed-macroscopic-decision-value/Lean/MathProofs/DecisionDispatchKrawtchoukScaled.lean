import MathProofs.DecisionDispatchKrawtchoukRecurrence
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def scaledWalsh (s:ℕ) (x:J→Bool):ℝ:=(s.factorial:ℝ)*levelWalsh s x
theorem scaled_walsh_zero (x:J→Bool):scaledWalsh 0 x=1:=by simp [scaledWalsh,level_walsh_zero]
theorem scaled_walsh_one (x:J→Bool):scaledWalsh 1 x=∑ i:J,bitSign (x i):=by simp [scaledWalsh,level_walsh_one]
theorem scaled_walsh_recurrence (s:ℕ) (x:J→Bool) (hs:s≤Fintype.card J):
    scaledWalsh (s+2) x=(∑ i:J,bitSign (x i))*scaledWalsh (s+1) x-
      ((s:ℝ)+1)*((Fintype.card J:ℝ)-(s:ℝ))*scaledWalsh s x:=by
  have H:=level_walsh_recurrence s x hs
  unfold scaledWalsh
  rw [show s+2=(s+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ s]
  push_cast
  have E:=congrArg (fun z:ℝ=>z*((s+1).factorial:ℝ)) H
  rw [Nat.factorial_succ s] at E
  push_cast at E
  linarith
def walshErr : ℕ→ℝ
  | 0 =>0
  | 1 =>0
  | s+2 =>walshErr (s+1)+(s+1:ℕ)*(1+walshErr s)
theorem walsh_err_nonneg (s:ℕ):0≤walshErr s:=by
  induction s using Nat.twoStepInduction with
  | zero=>simp [walshErr]
  | one=>simp [walshErr]
  | more s ih ih2=>
    rw [walshErr]
    exact add_nonneg ih2 (mul_nonneg (by positivity) (by linarith))
/-- Uniform finite estimate of the normalized monic Krawtchouk polynomial.
For |A| at least c n, the RHS is O_s(1/n), with explicit order constant. -/
theorem scaled_walsh_relative (s:ℕ) (x:J→Bool) (hs:s≤Fintype.card J)
    (a:ℝ) (ha:a=∑ i:J,bitSign (x i)) (ane:a≠0)
    (η:ℝ) (hn:0≤η) (h1:η≤1) (he:(Fintype.card J:ℝ)/a^2≤η):
    |scaledWalsh s x/a^s-1|≤walshErr s*η:=by
  induction s using Nat.twoStepInduction with
  | zero=>simp [scaled_walsh_zero,walshErr]
  | one=>rw [scaled_walsh_one,←ha,pow_one,div_self ane,sub_self,abs_zero];simp [walshErr]
  | more s ih ih2=>
    have h0:s≤Fintype.card J:=by omega
    have hnext:s+1≤Fintype.card J:=by omega
    have I:=ih h0
    have K:=ih2 hnext
    let C:=((s:ℝ)+1)*((Fintype.card J:ℝ)-(s:ℝ))/a^2
    have Q:scaledWalsh (s+2) x/a^(s+2)-1=
      (scaledWalsh (s+1) x/a^(s+1)-1)-C*(scaledWalsh s x/a^s):=by
      rw [scaled_walsh_recurrence s x h0,←ha]
      unfold C
      rw [pow_add,pow_add a s 1,pow_one]
      field_simp [ane]
      ring
    have n0:(s:ℝ)≤(Fintype.card J:ℝ):=by exact_mod_cast h0
    have cp:0≤C:=by unfold C; exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr n0)) (sq_nonneg a)
    have cmax:C≤((s:ℝ)+1)*η:=by
      unfold C
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_right (by linarith) (sq_nonneg a)).trans he
    have B:|scaledWalsh s x/a^s|≤1+walshErr s:=by
      have E:=abs_add (scaledWalsh s x/a^s-1) 1
      rw [sub_add_cancel,abs_one] at E
      exact E.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (walsh_err_nonneg s)])
    rw [Q]
    calc
      _≤|scaledWalsh (s+1) x/a^(s+1)-1|+|C*(scaledWalsh s x/a^s)|:=abs_sub _ _
      _≤walshErr (s+1)*η+(((s:ℝ)+1)*η)*(1+walshErr s):=by
        rw [abs_mul,abs_of_nonneg cp]
        exact add_le_add K (mul_le_mul cmax B (abs_nonneg _) (by positivity))
      _=walshErr (s+2)*η:=by rw [walshErr];push_cast;ring
#print axioms scaled_walsh_zero
#print axioms scaled_walsh_one
#print axioms scaled_walsh_recurrence
#print axioms walsh_err_nonneg
#print axioms scaled_walsh_relative
end
end DecisionDispatch
