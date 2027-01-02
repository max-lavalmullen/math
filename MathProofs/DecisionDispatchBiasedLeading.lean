import MathProofs.DecisionDispatchBiasedRecurrence
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
def biasedErr : ℕ→ℝ
  | 0=>0
  | 1=>0
  | j+2=>biasedErr (j+1)+(j+1:ℕ)*(1+biasedErr (j+1))+(j+1:ℕ)*(1+biasedErr j)
theorem biased_err_nonneg (s:ℕ):0≤biasedErr s:=by
  induction s using Nat.twoStepInduction with
  | zero=>simp [biasedErr]
  | one=>simp [biasedErr]
  | more s ih ih2=>rw [biasedErr];positivity
theorem centered_monic_zero (p:ℝ) (x:J→Bool):centeredMonic p 0 x=1:=by simp [centeredMonic,centered_level_zero]
theorem centered_monic_one (p:ℝ) (x:J→Bool):centeredMonic p 1 x=∑ i:J,centeredBit p (x i):=by simp [centeredMonic,centered_level_one]
/-- Leading coefficient controls both signed macroscopic tails, including
the diagonal term of the biased Krawtchouk recurrence. -/
theorem centered_monic_relative (p:ℝ) (hp:0≤p) (hp1:p≤1)
    (s:ℕ) (x:J→Bool) (hs:s≤Fintype.card J)
    (a:ℝ) (ha:a=∑ i:J,centeredBit p (x i)) (ane:a≠0)
    (η:ℝ) (hn:0≤η) (h1:η≤1)
    (hD:|(1-2*p)/a|≤η) (hV:p*(1-p)*(Fintype.card J:ℝ)/a^2≤η):
    |centeredMonic p s x/a^s-1|≤biasedErr s*η:=by
  induction s using Nat.twoStepInduction with
  | zero=>simp [centered_monic_zero,biasedErr]
  | one=>rw [centered_monic_one,←ha,pow_one,div_self ane,sub_self,abs_zero];simp [biasedErr]
  | more s ih ih2=>
    have h0:s≤Fintype.card J:=by omega
    have hnext:s+1≤Fintype.card J:=by omega
    have I:=ih h0
    have K:=ih2 hnext
    let C:ℝ:=p*(1-p)*((s:ℝ)+1)*((Fintype.card J:ℝ)-(s:ℝ))/a^2
    let D:ℝ:=(1-2*p)*(s+1:ℕ)/a
    have Q:centeredMonic p (s+2) x/a^(s+2)-1=
      (centeredMonic p (s+1) x/a^(s+1)-1)-D*(centeredMonic p (s+1) x/a^(s+1))-C*(centeredMonic p s x/a^s):=by
      rw [centered_monic_recurrence p s x h0,←ha]
      unfold C D
      rw [pow_add,pow_add a s 1,pow_one]
      field_simp [ane];ring
    have C0:0≤C:=by
      unfold C
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) (by positivity)) (sub_nonneg.mpr (by exact_mod_cast h0))) (sq_nonneg a)
    have Cm:C≤((s:ℝ)+1)*η:=by
      unfold C
      have Z:(s:ℝ)≤(Fintype.card J:ℝ):=by exact_mod_cast h0
      have E:p*(1-p)*((Fintype.card J:ℝ)-(s:ℝ))/a^2≤p*(1-p)*(Fintype.card J:ℝ)/a^2:=by
        apply div_le_div_of_nonneg_right _ (sq_nonneg a)
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp (sub_nonneg.mpr hp1))
        linarith [show 0≤(s:ℝ) by positivity]
      calc
        _=((s:ℝ)+1)*(p*(1-p)*((Fintype.card J:ℝ)-(s:ℝ))/a^2):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (E.trans hV) (by positivity)
    have Dm:|D|≤((s:ℝ)+1)*η:=by
      unfold D
      rw [show (1-2*p)*(s+1:ℕ)/a=((s:ℝ)+1)*((1-2*p)/a) by push_cast;ring,abs_mul,abs_of_nonneg (by positivity : 0≤(s:ℝ)+1)]
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    have B(j:ℕ)(h:|centeredMonic p j x/a^j-1|≤biasedErr j*η):|centeredMonic p j x/a^j|≤1+biasedErr j:=by
      have E:=abs_add (centeredMonic p j x/a^j-1) 1
      rw [sub_add_cancel,abs_one] at E
      exact E.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (biased_err_nonneg j)])
    rw [Q]
    calc
      _≤|(centeredMonic p (s+1) x/a^(s+1)-1)-D*(centeredMonic p (s+1) x/a^(s+1))|+|C*(centeredMonic p s x/a^s)|:=abs_sub _ _
      _≤(|centeredMonic p (s+1) x/a^(s+1)-1|+|D*(centeredMonic p (s+1) x/a^(s+1))|)+|C*(centeredMonic p s x/a^s)|:=add_le_add_right (abs_sub _ _) _
      _≤biasedErr (s+1)*η+(((s:ℝ)+1)*η)*(1+biasedErr (s+1))+(((s:ℝ)+1)*η)*(1+biasedErr s):=by
        rw [abs_mul,abs_mul,abs_of_nonneg C0]
        exact add_le_add (add_le_add K (mul_le_mul Dm (B (s+1) K) (abs_nonneg _) (by positivity))) (mul_le_mul Cm (B s I) (abs_nonneg _) (by positivity))
      _=biasedErr (s+2)*η:=by rw [biasedErr];push_cast;ring
#print axioms biased_err_nonneg
#print axioms centered_monic_zero
#print axioms centered_monic_one
#print axioms centered_monic_relative
end
end DecisionDispatch
