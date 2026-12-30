import MathProofs.DecisionStoppingErasureExact
namespace DecisionStoppingGeneralPayoff
noncomputable section
open Finset Set MeasureTheory
variable {S A:Type} [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A] [DecidableEq A]
theorem revealW_bounds (n m:ℕ) (oracle:S→A) (a0:A) (i:ℕ) (a:A) (x:ErasurePath S n):
    0≤revealW n m oracle a0 i a x ∧ revealW n m oracle a0 i a x≤1:=by
  unfold revealW
  split_ifs <;> norm_num
theorem revealw_bounds (n m i:ℕ) (x:ErasurePath S n):
    0≤revealw n m i x ∧ revealw n m i x≤1:=by
  unfold revealw
  split_ifs <;> norm_num
theorem oracle_exists (u:S→A→ℝ) : ∃ M:S→ℝ,∃ oracle:S→A,
    (∀ s a,u s a≤M s) ∧ (∀ s,u s (oracle s)=M s):=by
  classical
  have H:∀ s:S,∃ a:A,∀ b:A,u s b≤u s a:=by
    intro s
    obtain ⟨a,_,h⟩:=exists_max_image univ (u s) univ_nonempty
    exact ⟨a,fun b=>h b (mem_univ b)⟩
  choose oracle ho using H
  exact ⟨fun s=>u s (oracle s),oracle,ho,fun _=>rfl⟩
variable {X:Type} [Fintype X]
theorem oracle_policy_upper (p:X→ℝ) (PN:∀ x,0≤p x) (state:X→S)
    (u:S→A→ℝ) (M:S→ℝ) (UM:∀ s a,u s a≤M s)
    (W:ℕ→A→X→ℝ) (w:ℕ→X→ℝ) (WN:∀ i a x,0≤W i a x)
    (EW:∀ i x,w i x=∑ a,W i a x) (c:ℕ→ℝ) (CN:∀ i,0≤c i)
    (n:ℕ) (T:∀ x,∑ i∈range (n+1),w i x=1):
    finitePolicyNet p state u W w c n≤∑ x,p x*M (state x):=by
  unfold finitePolicyNet
  calc
    _≤∑ i∈range (n+1),∑ x,p x*(w i x*M (state x)):=by
      apply sum_le_sum
      intro i _
      have H:∀ x,0≤w i x:=fun x=>by rw [EW];exact sum_nonneg fun a _=>WN i a x
      have C:0≤c i*(∑ x,p x*w i x):=mul_nonneg (CN i) (sum_nonneg fun x _=>mul_nonneg (PN x) (H x))
      apply (sub_le_self _ C).trans
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [EW,sum_mul,mul_sum]
      exact sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (UM _ _) (WN i a x)) (PN x)
    _= _:=by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [←mul_sum,←sum_mul,T,one_mul]
#print axioms revealW_bounds
#print axioms revealw_bounds
#print axioms oracle_exists
#print axioms oracle_policy_upper
end
end DecisionStoppingGeneralPayoff
