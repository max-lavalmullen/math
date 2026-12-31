import MathProofs.DecisionStoppingErasedLoss
import MathProofs.DecisionStoppingAdviceSeedLaw
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m : ℕ} {U : Type} [Fintype U]

def bookMark (π : U→ℝ) (d : U→Fin (m+1)→Fin (n+1)) (k : Fin (n+1)) :=
  ∑ u,π u*(if k=bookLast (d u) then 1 else 0)

theorem max_default_loss (r : ℝ) (d : Fin (m+1)→Fin (n+1)) (k : Fin (n+1)) :
    feeGame r 1 (bookLast d) k=1-(if k=bookLast d then 1 else 0)+(r-1)*(if bookLast d < k then 1 else 0) := by
  unfold feeGame
  rcases lt_trichotomy (bookLast d) k with h|h|h
  · simp [h,ne_of_gt h]
  · rw [h];simp
  · simp [h,ne_of_lt h,not_lt.mpr h.le]

/-- Erased symbol directs to the maximum of the same book. -/
theorem marked_book_implements (r p : ℝ) (π : U→ℝ) (PS : ∑ u,π u=1)
    (d : U→Fin (m+1)→Fin (n+1)) :
    ∃ (E : U→Fin (n+1)→Fin (m+1)→ℝ) (B : U→Fin (m+1)→ℝ) (D : U→Fin (m+1)→Fin (n+1)→ℝ),
      (∀ u k z,0 ≤ E u k z)∧(∀ u k,∑ z,E u k z=1)∧
      (∀ u z,0 ≤ B u z)∧(∀ u,∑ z,B u z=1)∧
      (∀ u z k,0 ≤ D u z k)∧(∀ u z,∑ k,D u z k=1)∧
      ∀ k, (∑ u,π u*noisyRisk r 1 p (E u) (B u) (D u) k)=
        1-p*bookInclusion π d k-(1-p)*bookMark π d k+(r-1)*bookEarly π d k := by
  classical
  let E : U→Fin (n+1)→Fin (m+1)→ℝ := fun u k z=>if z=bestBookEncode (d u) k then 1 else 0
  let B : U→Fin (m+1)→ℝ := fun u z=>if z=bestBookEncode (d u) (bookLast (d u)) then 1 else 0
  let D : U→Fin (m+1)→Fin (n+1)→ℝ := fun u z j=>if j=d u z then 1 else 0
  refine ⟨E,B,D,?_,?_,?_,?_,?_,?_,fun k=>?_⟩
  · intro u k z;unfold E;split <;> norm_num
  · intro u k;simp [E]
  · intro u z;unfold B;split <;> norm_num
  · intro u;simp [B]
  · intro u z j;unfold D;split <;> norm_num
  · intro u z;simp [D]
  · have T (u : U) : privateRisk r 1 (E u) (D u) k=feeGame r 1 (d u (bestBookEncode (d u) k)) k := by simp [privateRisk,dateRisk,E,D]
    have V (u : U) : d u (bestBookEncode (d u) (bookLast (d u)))=bookLast (d u) := by
      unfold bestBookEncode;rw [dif_pos (bookLast_in _)];exact Classical.choose_spec (bookIndex_exists _ _ (bookLast_in _))
    have W (u : U) : privateRisk r 1 (fun _=>B u) (D u) k=feeGame r 1 (bookLast (d u)) k := by simp [privateRisk,dateRisk,B,D,V]
    simp_rw [noisyRisk,T,W,bestBook_loss,max_default_loss]
    have X (u : U) :
      π u*(p*(1-(if k∈pureBook (d u) then 1 else 0)+(r-1)*(if bookLast (d u) < k then 1 else 0))+
       (1-p)*(1-(if k=bookLast (d u) then 1 else 0)+(r-1)*(if bookLast (d u) < k then 1 else 0))) =
      π u-p*(π u*(if k∈pureBook (d u) then 1 else 0))-(1-p)*(π u*(if k=bookLast (d u) then 1 else 0))+
      (r-1)*(π u*(if bookLast (d u) < k then 1 else 0)) := by ring
    simp_rw [X,sum_add_distrib,sum_sub_distrib,←mul_sum,PS]
    rfl

variable {q d : ℕ}
theorem early_mark_zero (H : m ≤ q) (M : 0 < m) (W : Fin (d+1)→ℝ) (p : ℝ) (k : Fin q) :
    bookMark (seedWeight (q:=q) W p) (seedDecoder H M) (earlyEmbed q d k)=0 := by
  unfold bookMark
  apply sum_eq_zero;intro u _
  have N : earlyEmbed q d k≠topDate q u.1 := by
    intro h;have V:=congrArg Fin.val h;change k.val=q+u.1.val at V;omega
  simp [seedDecoder,plateauDecoder_last,N]

theorem top_mark (H : m ≤ q) (M : 0 < m) (W : Fin (d+1)→ℝ) (p : ℝ) (l : Fin (d+1)) :
    bookMark (seedWeight (q:=q) W p) (seedDecoder H M) (topDate q l)=W l := by
  unfold bookMark
  simp only [seedDecoder,plateauDecoder_last]
  have T (i : Fin (d+1)) : topDate q l=topDate q i↔l=i := by
    constructor
    · intro h;apply Fin.ext;have V:=congrArg Fin.val h;change q+l.val=q+i.val at V;omega
    · rintro rfl;rfl
  simp_rw [T]
  rw [seed_average_const (q:=q) W p (fun i=>if l=i then 1 else 0)]
  rw [sum_eq_single l]
  · simp
  · intro i _ hi;simp [Ne.symm hi]
  · simp

#print axioms marked_book_implements
#print axioms early_mark_zero
#print axioms top_mark
end
end DecisionStoppingErasedAdvice
