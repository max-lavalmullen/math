import MathProofs.DecisionDispatchPersuasionMomentSets
import MathProofs.DecisionDispatchPersuasionOperational
namespace DecisionDispatch
open Set Finset
noncomputable section
variable {J:Type} [Fintype J] [DecidableEq J]
/-- Enumerate all desired signal-specific moment mixtures in one finite
labelled raw law. No balance compensation has yet been appended. -/
theorem persuasion_joint_finite (p q:ℝ) (m:ℕ) (b y:J→ℝ) (bn:∀ j,0≤b j)
    (x:ℝ×ℝ) (hx:x∈persuasionJoint p q m b y):
    ∃ (I:Type) (_:Fintype I) (w t:I→ℝ) (label:I→J),
      (∀ i,0≤w i) ∧ (∀ i,-p≤t i) ∧ (∀ i,t i≤q) ∧
      (∀ j,∑ i,w i*(if label i=j then 1 else 0)=b j) ∧
      (∀ j,∑ i,w i*(if label i=j then 1 else 0)*t i=b j*y j) ∧
      (∑ i,w i*(t i)^(m+1)=x.1) ∧ (∑ i,w i*(t i)^m=x.2):=by
  obtain ⟨z,hz,rfl⟩:=hx
  choose I inst u t un tl tu us um uo ue using fun j=>persuasion_slice_finite p q m (y j) (z j) (hz j)
  letI (j:J):Fintype (I j):=inst j
  let w:(Σ j,I j)→ℝ:=fun i=>b i.1*u i.1 i.2
  let v:(Σ j,I j)→ℝ:=fun i=>t i.1 i.2
  refine ⟨Σ j,I j,inferInstance,w,v,Sigma.fst,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i;exact mul_nonneg (bn i.1) (un _ _)
  · intro i;exact tl _ _
  · intro i;exact tu _ _
  · intro j
    rw [Fintype.sum_sigma]
    simp only [w]
    have H(k:J):(∑ i:I k,b k*u k i*(if k=j then 1 else 0))=
        if k=j then b k else 0:=by
      split
      · simp only [if_pos ‹k=j›,mul_one,←mul_sum,us,mul_one]
      · simp only [if_neg ‹k≠j›,mul_zero,sum_const_zero]
    simp_rw [H]
    simp
  · intro j
    rw [Fintype.sum_sigma]
    simp only [w,v]
    have H(k:J):(∑ i:I k,b k*u k i*(if k=j then 1 else 0)*t k i)=
        if k=j then b k*y k else 0:=by
      by_cases h:k=j
      · simp only [if_pos h,mul_one,mul_assoc,←mul_sum,um]
      · simp [h]
    simp_rw [H]
    simp
  · rw [Fintype.sum_sigma,Prod.fst_sum]
    simp only [w,v,Prod.smul_fst,smul_eq_mul,mul_assoc,←mul_sum,uo]
  · rw [Fintype.sum_sigma,Prod.snd_sum]
    simp only [w,v,Prod.smul_snd,smul_eq_mul,mul_assoc,←mul_sum,ue]
#print axioms persuasion_joint_finite
end
end DecisionDispatch
