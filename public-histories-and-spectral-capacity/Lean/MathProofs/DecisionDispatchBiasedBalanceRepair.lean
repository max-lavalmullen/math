import MathProofs.DecisionDispatchBiasedTailDual
namespace DecisionDispatch
open Finset
noncomputable section
variable {I:Type} [Fintype I]
def signedRepairExtra (p m:ℝ) (b:Bool):ℝ:=if b then max 0 (-m)/(1-p) else max 0 m/p
def signedRepairEndpoint (p:ℝ) (b:Bool):ℝ:=if b then 1-p else -p
/-- Nonnegative balanced extension by two endpoint atoms. Shrinking by
one common factor returns the original budget. All bounded payoffs are
perturbed by at most twice their uniform bound times the added mass. -/
theorem biased_weighted_balance_repair (p B:ℝ) (hp:0<p) (hp1:p<1) (hB:0<B)
    (w t:I → ℝ) (wn:∀ i,0 ≤ w i) (hl:∀ i,-p ≤ t i) (hu:∀ i,t i ≤ 1-p)
    (hb:∑ i,w i ≤ B):
    ∃ (W T:I⊕Bool → ℝ),
      (∀ i,0 ≤ W i)∧(∀ i,-p ≤ T i)∧(∀ i,T i ≤ 1-p)∧
      (∑ i,W i ≤ B)∧(∑ i,W i*T i=0)∧
      (∀ (g:ℝ → ℝ) (C:ℝ),(∀ z,-p ≤ z → z ≤ 1-p → |g z| ≤ C) → 
        |(∑ i,w i*g (t i))-(∑ i,W i*g (T i))| ≤ 
          2*C*(|∑ i,w i*t i|/p+|∑ i,w i*t i|/(1-p))):=by
  let m:=∑ i,w i*t i
  let e:=∑ b:Bool,signedRepairExtra p m b
  let r:=B/(B+e)
  let v:I⊕Bool → ℝ:=Sum.elim w (signedRepairExtra p m)
  let T:I⊕Bool → ℝ:=Sum.elim t (signedRepairEndpoint p)
  let W(i:I⊕Bool):ℝ:=r*v i
  have epos:∀ b:Bool,0 ≤ signedRepairExtra p m b:=by
    intro b;cases b <;> simp only [signedRepairExtra,Bool.false_eq_true,if_false,if_true] <;>
      exact div_nonneg (le_max_left _ _) (by linarith)
  have en:0 ≤ e:=sum_nonneg fun i _=>epos i
  have Bep:0<B+e:=by linarith
  have rp:0 ≤ r:=div_nonneg hB.le Bep.le
  have r1:r ≤ 1:=(div_le_iff₀ Bep).mpr (by linarith)
  have E:(∑ b:Bool,signedRepairExtra p m b*signedRepairEndpoint p b)= -m:=by
    simp only [Fintype.sum_bool,signedRepairExtra,signedRepairEndpoint,Bool.false_eq_true,if_false,if_true]
    field_simp [hp.ne',show 1-p≠0 by linarith]
    rcases le_total m 0 with h|h
    · rw [max_eq_left h,max_eq_right (by linarith : 0 ≤  -m)];ring
    · rw [max_eq_right h,max_eq_left (by linarith : -m ≤ 0)];ring
  have budget:∑ i,v i ≤ B+e:=by
    rw [Fintype.sum_sum_type];change (∑ i,w i)+e ≤ B+e;linarith
  have zero:∑ i,v i*T i=0:=by
    rw [Fintype.sum_sum_type]
    change m+(∑ b:Bool,signedRepairExtra p m b*signedRepairEndpoint p b)=0
    rw [E];ring
  have eupper:e ≤ |m|/p+|m|/(1-p):=by
    unfold e
    simp only [Fintype.sum_bool,signedRepairExtra,if_true,if_false,Bool.false_eq_true]
    have A:max 0 m ≤ |m|:=max_le (abs_nonneg _) (le_abs_self _)
    have B:max 0 (-m) ≤ |m|:=max_le (abs_nonneg _) (neg_le_abs _)
    have U:=div_le_div_of_nonneg_right A hp.le
    have V:=div_le_div_of_nonneg_right B (sub_nonneg.mpr hp1.le)
    linarith
  refine ⟨W,T,?_,?_,?_,?_,?_,?_⟩
  · intro i;apply mul_nonneg rp
    cases i with | inl i=>exact wn i | inr i=>exact epos i
  · intro i;cases i with
    | inl i=>exact hl i
    | inr i=>cases i <;> simp [T,signedRepairEndpoint] <;> linarith
  · intro i;cases i with
    | inl i=>exact hu i
    | inr i=>cases i <;> simp [T,signedRepairEndpoint] <;> linarith
  · unfold W;rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left budget rp).trans (by unfold r;rw [div_mul_cancel₀ _ Bep.ne'])
  · unfold W;simp_rw [mul_assoc,←mul_sum];rw [zero,mul_zero]
  · intro g C H
    have Cp:0 ≤ C:=(abs_nonneg (g 0)).trans (H 0 (by linarith) (by linarith))
    let A:=∑ i,w i*g (t i)
    let Z:=∑ b:Bool,signedRepairExtra p m b*g (signedRepairEndpoint p b)
    have AB:|A| ≤ C*B:=by
      calc
        _ ≤ ∑ i,|w i*g (t i)|:=abs_sum_le_sum_abs _ _
        _ ≤ ∑ i,w i*C:=sum_le_sum fun i _=>by rw [abs_mul,abs_of_nonneg (wn i)];exact mul_le_mul_of_nonneg_left (H _ (hl i) (hu i)) (wn i)
        _ ≤ _:=by rw [←sum_mul,mul_comm C];exact mul_le_mul_of_nonneg_right hb Cp
    have ZB:|Z| ≤ C*e:=by
      calc
        _ ≤ ∑ b:Bool,|signedRepairExtra p m b*g (signedRepairEndpoint p b)|:=abs_sum_le_sum_abs _ _
        _ ≤ ∑ b:Bool,signedRepairExtra p m b*C:=by
          apply sum_le_sum;intro b _
          rw [abs_mul,abs_of_nonneg (epos b)]
          apply mul_le_mul_of_nonneg_left _ (epos b)
          cases b <;> apply H <;> simp [signedRepairEndpoint] <;> linarith
        _=_:=by unfold e;rw [←sum_mul];ring
    have Tsum:(∑ i,W i*g (T i))=r*(A+Z):=by
      unfold W;simp_rw [mul_assoc,←mul_sum];rw [Fintype.sum_sum_type];rfl
    rw [Tsum,show (∑ i,w i*g (t i))-r*(A+Z)=(1-r)*A-r*Z by unfold A;ring]
    have R:(1-r)*B+r*e ≤ 2*e:=by
      unfold r
      apply (le_of_mul_le_mul_right ?_ Bep)
      field_simp [Bep.ne']
      nlinarith [sq_nonneg e, mul_nonneg hB.le en]
    calc
      _ ≤ |(1-r)*A|+|r*Z|:=abs_sub _ _
      _=(1-r)*|A|+r*|Z|:=by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr r1),abs_of_nonneg rp]
      _ ≤ (1-r)*(C*B)+r*(C*e):=add_le_add (mul_le_mul_of_nonneg_left AB (sub_nonneg.mpr r1)) (mul_le_mul_of_nonneg_left ZB rp)
      _=C*((1-r)*B+r*e):=by ring
      _ ≤ C*(2*e):=mul_le_mul_of_nonneg_left R Cp
      _ ≤ _:=by rw [←mul_assoc,mul_comm C 2];exact mul_le_mul_of_nonneg_left eupper (by positivity)
#print axioms biased_weighted_balance_repair
end
end DecisionDispatch
