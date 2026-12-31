import MathProofs.DecisionStoppingAdviceAsymmetric
namespace DecisionStoppingAdvice
open Finset DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m : ℕ} {U : Type*} [Fintype U]

theorem bookLast_in (d : Fin (m+1) → Fin (n+1)) : bookLast d∈pureBook d :=
  (pureBook d).max'_mem (pureBook_nonempty d)

theorem bookIndex_exists (d : Fin (m+1) → Fin (n+1)) (k : Fin (n+1))
    (H : k∈pureBook d) : ∃ z,d z=k := by
  obtain ⟨z,_,hz⟩ := mem_image.mp H;exact ⟨z,hz⟩

/-- The encoder selects exact hit when available, otherwise the last
codebook date; an earlier miss costs r, a later miss costs 1. -/
def bestBookEncode (d : Fin (m+1) → Fin (n+1)) (k : Fin (n+1)) : Fin (m+1) :=
  if H : k∈pureBook d then Classical.choose (bookIndex_exists d k H)
  else Classical.choose (bookIndex_exists d (bookLast d) (bookLast_in d))

theorem bestBook_loss (r : ℝ) (d : Fin (m+1) → Fin (n+1)) (k : Fin (n+1)) :
    feeGame r 1 (d (bestBookEncode d k)) k =
        1-(if k∈pureBook d then 1 else 0)+(r-1)*(if bookLast d < k then 1 else 0) := by
  classical
  by_cases H : k∈pureBook d
  · have E : d (bestBookEncode d k)=k := by unfold bestBookEncode;rw [dif_pos H];exact Classical.choose_spec (bookIndex_exists d k H)
    have Q : k≤bookLast d := (pureBook d).le_max' k H
    simp [E,H,feeGame,not_lt.mpr Q]
  · have E : d (bestBookEncode d k)=bookLast d := by
      unfold bestBookEncode;rw [dif_neg H];exact Classical.choose_spec (bookIndex_exists d (bookLast d) (bookLast_in d))
    rcases lt_trichotomy (bookLast d) k with h|h|h
    · simp [E,H,feeGame,h]
    · exact (H (h ▸ bookLast_in d)).elim
    · simp [E,H,feeGame,not_lt.mpr h.le,h]

def bookInclusion (π : U → ℝ) (d : U → Fin (m+1) → Fin (n+1)) (k : Fin (n+1)) : ℝ :=
  ∑ u,π u*(if k∈pureBook (d u) then 1 else 0)

def bookEarly (π : U → ℝ) (d : U → Fin (m+1) → Fin (n+1)) (k : Fin (n+1)) : ℝ :=
  ∑ u,π u*(if bookLast (d u) < k then 1 else 0)

theorem book_mixture_loss (r : ℝ) (π : U → ℝ) (PS : ∑ u,π u=1)
    (d : U → Fin (m+1) → Fin (n+1)) (k : Fin (n+1)) :
    ∑ u,π u*feeGame r 1 (d u (bestBookEncode (d u) k)) k =
      1-bookInclusion π d k+(r-1)*bookEarly π d k := by
  simp_rw [bestBook_loss,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,PS]
  unfold bookInclusion bookEarly
  rw [mul_sum]
  congr 1;apply sum_congr rfl;intro u _;ring

theorem book_mixture_equalizer (r g : ℝ) (π : U → ℝ) (PS : ∑ u,π u=1)
    (d : U → Fin (m+1) → Fin (n+1))
    (H : ∀ k,bookInclusion π d k-(r-1)*bookEarly π d k=g) :
    ∀ k,∑ u,π u*feeGame r 1 (d u (bestBookEncode (d u) k)) k=1-g := by
  intro k;rw [book_mixture_loss r π PS d k];linarith only [H k]

/-- Operational deterministic encoder/decoder kernels induced by a
common-seed book lottery. The exact saddle certificates use these. -/
theorem book_mixture_implements (r : ℝ) (π : U → ℝ) (PS : ∑ u,π u=1)
    (d : U → Fin (m+1) → Fin (n+1)) :
    ∃ (E : U → Fin (n+1) → Fin (m+1) → ℝ) (D : U → Fin (m+1) → Fin (n+1) → ℝ),
      (∀ u k z,0 ≤ E u k z) ∧ (∀ u k,∑ z,E u k z=1) ∧
      (∀ u z j,0 ≤ D u z j) ∧ (∀ u z,∑ j,D u z j=1) ∧
      ∀ k, (∑ u,π u*privateRisk r 1 (E u) (D u) k)=1-bookInclusion π d k+(r-1)*bookEarly π d k := by
  classical
  let E : U → Fin (n+1) → Fin (m+1) → ℝ := fun u k z=>if z=bestBookEncode (d u) k then 1 else 0
  let D : U → Fin (m+1) → Fin (n+1) → ℝ := fun u z j=>if j=d u z then 1 else 0
  refine ⟨E,D,?_,?_,?_,?_,fun k=>?_⟩
  · intro u k z;unfold E;split <;> norm_num
  · intro u k;simp [E]
  · intro u z j;unfold D;split <;> norm_num
  · intro u z;simp [D]
  · have T (u : U) : privateRisk r 1 (E u) (D u) k = feeGame r 1 (d u (bestBookEncode (d u) k)) k := by
      simp [privateRisk,dateRisk,E,D]
    simp_rw [T]
    exact book_mixture_loss r π PS d k

#print axioms bestBook_loss
#print axioms book_mixture_loss
#print axioms book_mixture_equalizer
#print axioms book_mixture_implements
end
end DecisionStoppingAdvice
