import MathProofs.CorrelationGapFiniteLowMassHitMargin

namespace MathProofs.CorrelationGapFinite
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- Submodularity bounds the excess over a singleton by the sum of
the excesses over it of the pairs rooted at that singleton. -/
theorem submodular_rooted_pair_bound {f : Bundle I → ℝ}
    (hf : Admissible f) (i : I) (A : Finset I) (notin : i∉A) :
    f (bits (insert i A))-f (single i)≤
      ∑ j∈A, (f (union (single i) (single j))-f (single i)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have e : bits ({i} : Finset I)=single i := by funext l; simp [bits,single]
    simp [e]
  | @insert j A hj ind =>
    have ne : j≠i := by
      intro e
      subst j
      exact notin (Finset.mem_insert_self i A)
    have ni : i∉A := fun hi=>notin (Finset.mem_insert_of_mem hi)
    let B := bits (insert i A)
    let C := union (single i) (single j)
    have int : inter B C=single i := by
      funext l
      by_cases li : l=i
      · subst l
        simp [B,C,bits,single,union,inter]
      · by_cases lj : l=j
        · subst l
          simp [B,C,bits,single,union,inter,ne,hj]
        · simp [B,C,bits,single,union,inter,li,lj]
    have uni : union B C=bits (insert i (insert j A)) := by
      funext l
      by_cases li : l=i
      · subst l
        simp [B,C,bits,single,union]
      · by_cases lj : l=j
        · subst l
          simp [B,C,bits,single,union]
        · simp [B,C,bits,single,union,li,lj]
    have H := hf.2.2 B C
    rw [int,uni] at H
    rw [Finset.sum_insert hj]
    change f (bits (insert i (insert j A)))-f (single i)≤
      f C-f (single i)+∑ l∈A,(f (union (single i) (single l))-f (single i))
    have T := ind ni
    change f B-f (single i)≤_ at T
    linarith only [H,T]

#print axioms submodular_rooted_pair_bound
end
end MathProofs.CorrelationGapFinite
