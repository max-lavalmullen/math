import MathProofs.DecisionDispatchPersuasionJointFinite
import MathProofs.DecisionDispatchPersuasionResidualPrice
namespace DecisionDispatch
open Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- The exact residual spectral budget is realized by a single nonzero
endpoint atom, not just by an abstract unlabelled moment. -/
theorem persuasion_residual_raw (p q H:ℝ) (hp:0 < p) (hq:0 < q) (s:ℕ):
    ∃ w t:ℝ,0≤w ∧ -p≤t ∧ t≤q ∧ w*t^(2*s+1)=-H ∧
      w*t^(2*s)=persuasionResidual p q H:=by
  let t:ℝ:=if 0≤H then -p else q
  have tn:t≠0:=by unfold t;split <;> linarith
  have E:persuasionResidual p q H*t= -H:=by
    by_cases h:0≤H
    · have L:-H/q≤H/p:=(div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hq.le).trans (div_nonneg h hp.le)
      simp only [persuasionResidual,max_eq_left L,t,if_pos h]
      field_simp [hp.ne'] <;> ring
    · have L:H/p≤ -H/q:=(div_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge h)) hp.le).trans
        (div_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))) hq.le)
      simp only [persuasionResidual,max_eq_right L,t,if_neg h]
      field_simp [hq.ne']
  have N:0≤persuasionResidual p q H:=by
    unfold persuasionResidual
    by_cases h:0≤H
    · exact (div_nonneg h hp.le).trans (le_max_left _ _)
    · exact (div_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))) hq.le).trans (le_max_right _ _)
  let w:ℝ:=persuasionResidual p q H/t^(2*s)
  have P:0≤t^(2*s):=by rw [pow_mul];positivity
  have W:w*t^(2*s)=persuasionResidual p q H:=div_mul_cancel₀ _ (pow_ne_zero _ tn)
  refine ⟨w,t,div_nonneg N P,?_,?_,?_,W⟩
  · unfold t;split <;> linarith
  · unfold t;split <;> linarith
  · rw [pow_succ,←mul_assoc,W,E]

theorem persuasion_balanced_finite (p q:ℝ) (hp:0 < p) (hq:0 < q) (s:ℕ)
    (b y:J→ℝ) (bn:∀ j,0≤b j) (x:ℝ×ℝ) (hx:x∈persuasionJoint p q (2*s) b y):
    ∃ (I:Type) (_:Fintype I) (w t:I→ℝ) (label:I→Option J),
      (∀ i,0≤w i) ∧ (∀ i,-p≤t i) ∧ (∀ i,t i≤q) ∧
      (∀ j,persuasionRareMass w label j=b j) ∧
      (∀ j,∑ i,w i*(if label i=some j then 1 else 0)*t i=b j*y j) ∧
      (∑ i,w i*(t i)^(2*s+1)=0) ∧
      (∑ i,w i*(t i)^(2*s)=x.2+persuasionResidual p q x.1):=by
  obtain ⟨I,inst,w,t,label,wn,tl,tu,WM,MY,OO,EE⟩:=persuasion_joint_finite p q (2*s) b y bn x hx
  letI:Fintype I:=inst
  obtain ⟨v,r,vn,rl,ru,O,E⟩:=persuasion_residual_raw p q x.1 hp hq s
  let w':I⊕Unit→ℝ:=Sum.elim w (fun _=>v)
  let t':I⊕Unit→ℝ:=Sum.elim t (fun _=>r)
  let L:I⊕Unit→Option J:=Sum.elim (some ∘ label) (fun _=>none)
  refine ⟨I⊕Unit,inferInstance,w',t',L,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i;cases i <;> simp [w',wn,vn]
  · intro i;cases i <;> simp [t',tl,rl]
  · intro i;cases i <;> simp [t',tu,ru]
  · intro j;unfold persuasionRareMass
    rw [Fintype.sum_sum_type]
    simpa [w',L] using WM j
  · intro j;rw [Fintype.sum_sum_type]
    simpa [w',t',L] using MY j
  · rw [Fintype.sum_sum_type]
    simp [w',t',OO,O]
  · rw [Fintype.sum_sum_type]
    simp [w',t',EE,E]
#print axioms persuasion_residual_raw
#print axioms persuasion_balanced_finite
end
end DecisionDispatch
