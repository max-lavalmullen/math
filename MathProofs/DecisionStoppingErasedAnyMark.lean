import MathProofs.DecisionStoppingErasedLowBook
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m : ℕ} {U : Type} [Fintype U]

theorem arbitrary_default_loss (r : ℝ) (j k : Fin (n+1)) :
    feeGame r 1 j k=1-(if k=j then 1 else 0)+(r-1)*(if j<k then 1 else 0) := by
  unfold feeGame
  rcases lt_trichotomy j k with h|h|h
  · simp [h,ne_of_gt h]
  · rw [h];simp
  · simp [h,ne_of_lt h,not_lt.mpr h.le]

def markedGain (r p : ℝ) (d : Fin (m+1)→Fin (n+1)) (j k : Fin (n+1)) : ℝ :=
  p*((if k∈pureBook d then 1 else 0)-(r-1)*(if bookLast d<k then 1 else 0))+
  (1-p)*((if k=j then 1 else 0)-(r-1)*(if j<k then 1 else 0))

theorem arbitrary_mark_implements (r p : ℝ) (π : U→ℝ) (PS : ∑ u,π u=1)
    (d : U→Fin (m+1)→Fin (n+1)) (j : U→Fin (m+1)) :
    ∃ (E : U→Fin (n+1)→Fin (m+1)→ℝ) (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ),
      (∀ u k z,0 ≤ E u k z)∧(∀ u k,∑ z,E u k z=1)∧
      (∀ u z,0 ≤ B u z)∧(∀ u,∑ z,B u z=1)∧
      (∀ u z k,0 ≤ D u z k)∧(∀ u z,∑ k,D u z k=1)∧
      ∀ k, (∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k)=
        1-∑ u,π u*markedGain r p (d u) (d u (j u)) k := by
  classical
  let E : U→Fin (n+1)→Fin (m+1)→ℝ := fun u k z=>if z=bestBookEncode (d u) k then 1 else 0
  let B : U→Fin (m+1)→ℝ := fun u z=>if z=j u then 1 else 0
  let D : U→Fin (m+1)→Fin (n+1)→ℝ := fun u z j=>if j=d u z then 1 else 0
  refine ⟨E,B,D,?_,?_,?_,?_,?_,?_,fun k=>?_⟩
  · intro u k z;unfold E;split <;> norm_num
  · intro u k;simp [E]
  · intro u z;unfold B;split <;> norm_num
  · intro u;simp [B]
  · intro u z j;unfold D;split <;> norm_num
  · intro u z;simp [D]
  · have T (u : U) : privateRisk r 1 (E u) (D u) k=feeGame r 1 (d u (bestBookEncode (d u) k)) k := by simp [privateRisk,dateRisk,E,D]
    have W (u : U) : privateRisk r 1 (fun _=>B u) (D u) k=feeGame r 1 (d u (j u)) k := by simp [privateRisk,dateRisk,B,D]
    have V (u : U) : noisyRisk r 1 p (E u) (B u) (D u) k=1-markedGain r p (d u) (d u (j u)) k := by
      rw [noisyRisk,T,W,bestBook_loss,arbitrary_default_loss];unfold markedGain;ring
    simp_rw [V,mul_sub,mul_one,sum_sub_distrib,PS]

#print axioms arbitrary_mark_implements
end
end DecisionStoppingErasedAdvice
