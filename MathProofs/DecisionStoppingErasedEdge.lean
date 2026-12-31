import MathProofs.DecisionStoppingErasedGeneral
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section

theorem one_message_erased_invariant (r p p' : ℝ) {n : ℕ}
    (E : Fin (n+1)→Fin 1→ℝ) (B : Fin 1→ℝ) (D : Fin 1→Fin (n+1)→ℝ)
    (ES : ∀ k,∑ z,E k z=1) (BS : ∑ z,B z=1) (k : Fin (n+1)) :
    noisyRisk r 1 p E B D k=noisyRisk r 1 p' E B D k := by
  have H (k : Fin (n+1)) : E k 0=1 := by simpa [Fin.sum_univ_one] using ES k
  have J : B 0=1 := by simpa [Fin.sum_univ_one] using BS
  have K : privateRisk r 1 E D k=privateRisk r 1 (fun _=>B) D k := by
    simp [privateRisk,Fin.sum_univ_one,H,J]
  unfold noisyRisk
  rw [K];ring

theorem erased_one_message_exact (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p≤1) (n : ℕ) :
    ErasedExact r p n 0 (1/geoPrefix r (n+1)) := by
  have V := erased_low_exact r 0 R (by norm_num) (by norm_num) n 0 (by omega) (by simp)
  have K : lowGain r 0 0 (n+1-0)=1/geoPrefix r (n+1) := by simp [lowGain,geoPrefix]
  rw [K] at V
  constructor
  · intro U I π E B D F
    obtain ⟨k,T⟩:=V.1 U π E B D F
    obtain ⟨PN,PS,EN,ES,BN,BS,DN,DS⟩:=F
    refine ⟨k,?_⟩
    simp_rw [one_message_erased_invariant r p 0 _ _ _ (ES _) (BS _)]
    exact T
  · obtain ⟨U,I,π,E,B,D,F,T⟩:=V.2
    letI:=I
    obtain ⟨PN,PS,EN,ES,BN,BS,DN,DS⟩:=F
    refine ⟨U,I,π,E,B,D,⟨PN,PS,EN,ES,BN,BS,DN,DS⟩,fun k=>?_⟩
    simp_rw [one_message_erased_invariant r p 0 _ _ _ (ES _) (BS _)]
    exact T k

theorem erased_full_book_exact (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p < 1) (n : ℕ) :
    ErasedExact r p n n (p+(1-p)/geoPrefix r (n+1)) := by
  have V:=erased_low_exact r p R P PU n n (by omega) (by simpa [geoPrefix] using PU.le)
  have H : lowGain r p n (n+1-n)=p+(1-p)/geoPrefix r (n+1) := by
    rw [show n+1-n=1 by omega]
    unfold lowGain
    have D : 0 < geoPrefix r (n+1) := by linarith [geoPrefix_succ_ge_one r (by linarith) n]
    rw [show 1+n=n+1 by omega]
    field_simp
    have EQ := geoPrefix_add r 1 n
    rw [show 1+n=n+1 by omega] at EQ
    have O : geoPrefix r 1=1 := by simp [geoPrefix]
    rw [O,pow_one] at EQ
    nlinarith
  rw [show n+1-n=1 by omega] at V H
  rw [H] at V
  exact V

theorem erased_perfect_book (r : ℝ) (R : 1≤r) (n : ℕ) : ErasedExact r 1 n n 1 := by
  constructor
  · intro U I π E B D F
    obtain ⟨PN,PS,EN,ES,BN,BS,DN,DS⟩:=F
    refine ⟨0,?_⟩
    simp only [sub_self,noisyRisk,one_mul,zero_mul,add_zero]
    apply sum_nonneg;intro u _
    apply mul_nonneg (PN _)
    unfold privateRisk dateRisk
    apply sum_nonneg;intro z _
    apply mul_nonneg (EN _ _ _)
    apply sum_nonneg;intro j _
    apply mul_nonneg (DN _ _ _)
    unfold feeGame;split_ifs <;> linarith
  · classical
    let π : Unit→ℝ := fun _=>1
    let E : Unit→Fin (n+1)→Fin (n+1)→ℝ := fun _ k z=>if z=k then 1 else 0
    let B : Unit→Fin (n+1)→ℝ := fun _ z=>if z=0 then 1 else 0
    let D : Unit→Fin (n+1)→Fin (n+1)→ℝ := fun _ z j=>if j=z then 1 else 0
    refine ⟨Unit,inferInstance,π,E,B,D,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · intro u;simp [π]
    · simp [π]
    · intro u k z;unfold E;split <;> norm_num
    · intro u k;simp [E]
    · intro u z;unfold B;split <;> norm_num
    · intro u;simp [B]
    · intro u z k;unfold D;split <;> norm_num
    · intro u z;simp [D]
    · intro k;simp [π,E,D,noisyRisk,privateRisk,dateRisk,feeGame]
      apply sum_eq_zero;intro x _;split_ifs <;> simp_all

theorem erased_full_book_all_p (r p : ℝ) (R : 1≤r) (P : 0≤p) (PU : p≤1) (n : ℕ) :
    ErasedExact r p n n (p+(1-p)/geoPrefix r (n+1)) := by
  by_cases h : p < 1
  · exact erased_full_book_exact r p R P h n
  have Q : p=1:=le_antisymm PU (le_of_not_gt h)
  rw [Q]
  simpa using erased_perfect_book r R n

#print axioms erased_perfect_book
#print axioms erased_full_book_all_p
#print axioms erased_one_message_exact
#print axioms erased_full_book_exact
end
end DecisionStoppingErasedAdvice
