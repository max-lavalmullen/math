import MathProofs.DecisionStoppingCompatibility
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset

def weightedDefect {J:Type*} [Fintype J] [Nonempty J] (v:J→ℕ→ℝ) (r w:ℕ→ℝ) (n:ℕ):ℝ:=
  univ.inf' univ_nonempty (fun j=>∑ i∈range (n+1),w i*(v j i-r i))

theorem weightedDefect_zero_iff {J:Type*} [Fintype J] [Nonempty J]
    (v:J→ℕ→ℝ) (r w:ℕ→ℝ) (n:ℕ) (W:∀ i,0≤w i) (LB:∀ j i,r i≤v j i):
    weightedDefect v r w n=0 ↔
      ∃ j:J,∀ i∈range (n+1),0<w i→v j i=r i:=by
  classical
  unfold weightedDefect
  have N (j:J) (i:ℕ):0≤w i*(v j i-r i):=mul_nonneg (W i) (sub_nonneg.mpr (LB j i))
  obtain ⟨j,_,HJ⟩:=exists_mem_eq_inf' (s:=univ) univ_nonempty
    (fun j=>∑ i∈range (n+1),w i*(v j i-r i))
  constructor
  · intro H;rw [HJ] at H
    refine ⟨j,fun i hi wi=>?_⟩
    have L:=single_le_sum (fun k (_:k∈range (n+1))=>N j k) hi
    rw [H] at L
    by_contra h
    have P:0<v j i-r i:=sub_pos.mpr (lt_of_le_of_ne (LB j i) (Ne.symm h))
    exact (not_lt_of_ge L) (mul_pos wi P)
  · rintro ⟨k,K⟩
    apply le_antisymm
    · apply (inf'_le _ (mem_univ k)).trans
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      by_cases h:0<w i
      · simp [K i hi h]
      · have E:w i=0:=le_antisymm (le_of_not_gt h) (W i)
        simp [E]
    · rw [HJ]
      exact sum_nonneg fun i _=>N j i

end
end DecisionStoppingGeneralPayoff
