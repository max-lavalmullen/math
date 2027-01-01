import MathProofs.DecisionDispatchBiasedWeightedRealization
namespace DecisionDispatch
open Finset
noncomputable section
variable {I:Type} [Fintype I]
/-- Contract a closed-budget weighted law, then add a small zero-payoff
balanced pair. This treats the zero law and boundary simultaneously. -/
theorem biased_weighted_interior_approx (p B c r a:ℝ)
    (hp:0<p) (hp1:p<1) (hB:0<B) (hr:0<r) (hr1:r<1)
    (ha:0<a) (hap:a≤p) (ha1:a≤1-p) (hac:a<c)
    (odd:Bool) (w t:I→ℝ) (wn:∀ i,0≤w i) (lo:∀ i,-p≤t i) (hi:∀ i,t i≤1-p)
    (bud:∑ i,w i≤B) (bal:odd=true → ∑ i,w i*t i=0):
    ∃ W T:I⊕Bool→ℝ,
      (∀ i,0≤W i)∧(∀ i,-p≤T i)∧(∀ i,T i≤1-p)∧
      (∑ i,W i<B)∧(0<∑ i,W i*(if T i=0 then 0 else 1))∧
      (odd=true → ∑ i,W i*T i=0)∧
      (∀ (g:ℝ→ℝ), (∀ x,|x|<c → g x=0) →
        (∑ i,W i*g (T i)) = r*(∑ i,w i*g (t i))):=by
  let e:ℝ:=(1-r)*B/4
  let W:I⊕Bool→ℝ:=Sum.elim (fun i=>r*w i) (fun _=>e)
  let T:I⊕Bool→ℝ:=Sum.elim t (fun b=>if b then a else -a)
  have ep:0<e:=div_pos (mul_pos (sub_pos.mpr hr1) hB) (by norm_num)
  refine ⟨W,T,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i;cases i with
    | inl i=>exact mul_nonneg hr.le (wn i)
    | inr i=>exact ep.le
  · intro i;cases i with
    | inl i=>exact lo i
    | inr i=>cases i <;> simp [T] <;> linarith
  · intro i;cases i with
    | inl i=>exact hi i
    | inr i=>cases i <;> simp [T] <;> linarith
  · rw [Fintype.sum_sum_type]
    simp only [W,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,←mul_sum]
    have Z:=mul_le_mul_of_nonneg_left bud hr.le
    unfold e
    nlinarith
  · rw [Fintype.sum_sum_type]
    simp only [W,T,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,
      ha.ne',neg_ne_zero.mpr ha.ne',mul_one]
    have Z:0≤∑ i,r*w i*(if t i=0 then 0 else 1):=by
      apply sum_nonneg;intro i _
      split <;> simp [mul_nonneg hr.le (wn i)]
    linarith
  · intro h
    rw [Fintype.sum_sum_type]
    simp only [W,T,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
    simp_rw [mul_assoc,←mul_sum,bal h]
    ring
  · intro g gz
    have H:g a=0:=gz a (by simpa [abs_of_pos ha] using hac)
    have J:g (-a)=0:=gz (-a) (by simpa [abs_of_pos ha] using hac)
    rw [Fintype.sum_sum_type]
    simp only [W,T,Sum.elim_inl,Sum.elim_inr,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,H,J,mul_zero,add_zero]
    simp_rw [mul_assoc,←mul_sum]
#print axioms biased_weighted_interior_approx
end
end DecisionDispatch
