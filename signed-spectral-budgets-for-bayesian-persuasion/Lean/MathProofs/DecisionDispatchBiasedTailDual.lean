import MathProofs.DecisionDispatchBiasedMarginals
namespace DecisionDispatch
open Finset
noncomputable section
variable {I:Type} [Fintype I]
/-- Any affine majorant of the payoff on a finite weighted zero-mean
tail region produces a sharp-budget dual certificate. -/
theorem balanced_tail_affine_upper (w t:I→ℝ) (g:ℝ→ℝ) (B C D:ℝ)
    (hw:∀ i,0≤w i) (hb:∑ i,w i≤B) (hc:0≤C)
    (hm:∑ i,w i*t i=0) (H:∀ i,g (t i)≤C+D*t i):
    ∑ i,w i*g (t i)≤B*C:=by
  calc
    _ ≤ ∑ i,w i*(C+D*t i):=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (H i) (hw i)
    _ = C*(∑ i,w i)+D*(∑ i,w i*t i):=by
      simp_rw [mul_add,sum_add_distrib,←sum_mul,show ∀ i: I,w i*(D*t i)=D*(w i*t i) by intro;ring,←mul_sum]
      ring
    _≤B*C:=by rw [hm,mul_zero,add_zero,mul_comm C];exact mul_le_mul_of_nonneg_right hb hc
def oneSidedTailPayoff (s:ℕ) (a t:ℝ):ℝ:=if a≤t then 1/t^(2*s) else 0
def oneSidedOddConstant (s:ℕ) (p a:ℝ):ℝ:=p/((p+a)*a^(2*s))
theorem one_sided_odd_majorant (s:ℕ) (p a t:ℝ) (hp:0<p) (ha:0<a) (ht:-p≤t):
    oneSidedTailPayoff s a t≤oneSidedOddConstant s p a*(1+t/p):=by
  have cp:0<oneSidedOddConstant s p a:=by unfold oneSidedOddConstant;positivity
  have L:0≤1+t/p:=by
    have H:= (div_le_div_of_nonneg_right ht hp.le)
    rw [neg_div,div_self hp.ne'] at H
    linarith
  by_cases H:a≤t
  · unfold oneSidedTailPayoff
    rw [if_pos H]
    have tp:0<t:=ha.trans_le H
    have N:oneSidedOddConstant s p a*(1+a/p)=1/a^(2*s):=by
      unfold oneSidedOddConstant
      field_simp [hp.ne',ha.ne',show p+a≠0 by positivity]
      ring
    calc
      _≤1/a^(2*s):=one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_left₀ ha.le H _)
      _=_:=N.symm
      _≤_:=mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right H hp.le) _) cp.le
  · unfold oneSidedTailPayoff
    rw [if_neg H]
    exact mul_nonneg cp.le L
theorem one_sided_odd_tail_upper (s:ℕ) (p a B:ℝ) (w t:I→ℝ)
    (hp:0<p) (ha:0<a) (hw:∀ i,0≤w i) (ht:∀ i,-p≤t i)
    (hb:∑ i,w i≤B) (hm:∑ i,w i*t i=0):
    ∑ i,w i*oneSidedTailPayoff s a (t i)≤B*oneSidedOddConstant s p a:=by
  let C:=oneSidedOddConstant s p a
  apply balanced_tail_affine_upper w t _ B C (C/p) hw hb (by unfold C oneSidedOddConstant;positivity) hm
  intro i
  have H:=one_sided_odd_majorant s p a (t i) hp ha (ht i)
  change _≤C*(1+t i/p) at H
  exact H.trans (by ring_nf;exact le_rfl)
/-- Two atoms at the negative endpoint and the positive threshold
attain the affine certificate exactly. -/
theorem one_sided_odd_tail_attained (s:ℕ) (p a B:ℝ) (hp:0<p) (ha:0<a) (hB:0≤B):
    ∃ w t:Bool→ℝ,(∀ i,0≤w i)∧(∀ i,-p≤t i)∧(∑ i,w i=B)∧
      (∑ i,w i*t i=0)∧∑ i,w i*oneSidedTailPayoff s a (t i)=B*oneSidedOddConstant s p a:=by
  let w:Bool→ℝ:=fun b=>if b then B*p/(p+a) else B*a/(p+a)
  let t:Bool→ℝ:=fun b=>if b then a else -p
  have P:0<p+a:=by positivity
  refine ⟨w,t,?_,?_,?_,?_,?_⟩
  · intro i;cases i <;> simp [w] <;> positivity
  · intro i;cases i <;> simp [t] <;> linarith
  · simp only [Fintype.sum_bool,w,if_true,if_false]
    field_simp [P.ne'];ring
  · simp only [Fintype.sum_bool,w,t,if_true,if_false]
    field_simp [P.ne'];ring
  · simp [Fintype.sum_bool,w,t,oneSidedTailPayoff,show ¬ a≤ -p by linarith,oneSidedOddConstant]
    field_simp [P.ne',ha.ne'] <;> ring
#print axioms balanced_tail_affine_upper
#print axioms one_sided_odd_majorant
#print axioms one_sided_odd_tail_upper
#print axioms one_sided_odd_tail_attained
end
end DecisionDispatch
