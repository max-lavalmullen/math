import MathProofs.DecisionStoppingErasedAchieve
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
variable {n m : ℕ}

def erasedGain (p : ℝ) (N M q r : ℕ) : ℝ :=
  if r=0 then (p*M+(1-p))/N
  else min ((p*M+(1-p))/N) ((p+(1-p)/r)/(q+1))

theorem gain_constraints (p : ℝ) (P : 0 ≤ p) (PU : p ≤ 1) (N M q r : ℕ)
    (N0 : 0 < N) (M0 : 0 < M) :
    let g:=erasedGain p N M q r
    0 ≤ g ∧ g*N ≤ p*M+(1-p) ∧ (r:ℝ)*(g*(q+1)-p) ≤ 1-p := by
  dsimp
  have N' : 0 < (N:ℝ) := by exact_mod_cast N0
  have Q : 0 < (q+1:ℝ) := by positivity
  have A : 0 ≤ p*(M:ℝ)+(1-p) := add_nonneg (mul_nonneg P (Nat.cast_nonneg _)) (by linarith)
  by_cases H : r=0
  · subst r
    unfold erasedGain
    simp only [if_true,Nat.cast_zero,zero_mul]
    exact ⟨div_nonneg A N'.le,(le_div_iff₀ N').mp le_rfl,by linarith⟩
  · have R : 0 < (r:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero H)
    unfold erasedGain
    rw [if_neg H]
    refine ⟨le_min (div_nonneg A N'.le) (div_nonneg (add_nonneg P (div_nonneg (by linarith) R.le)) Q.le),?_,?_⟩
    · exact (le_div_iff₀ N').mp (min_le_left _ _)
    · have Z : min ((p*M+(1-p))/N) ((p+(1-p)/r)/(q+1))*(q+1) ≤ p+(1-p)/r :=
        (le_div_iff₀ Q).mp (min_le_right _ _)
      have Y : min ((p*M+(1-p))/N) ((p+(1-p)/r)/(q+1))*(q+1)-p≤(1-p)/r := by linarith
      simpa [mul_comm] using (le_div_iff₀ R).mp Y

theorem gain_maximal (p g : ℝ) (N M q r : ℕ) (N0 : 0 < N)
    (A : g*N ≤ p*M+(1-p)) (B : (r:ℝ)*(g*(q+1)-p) ≤ 1-p) : g ≤ erasedGain p N M q r := by
  have N' : 0 < (N:ℝ) := by exact_mod_cast N0
  have Q : 0 < (q+1:ℝ) := by positivity
  unfold erasedGain
  split_ifs with h
  · exact (le_div_iff₀ N').mpr A
  · have R : 0 < (r:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h)
    apply le_min ((le_div_iff₀ N').mpr A)
    apply (le_div_iff₀ Q).mpr
    have V := (le_div_iff₀ R).mpr (show (g*(q+1)-p)*r≤1-p by simpa [mul_comm] using B)
    linarith

theorem erased_private_exact (p : ℝ) (P : 0 ≤ p) (PU : p ≤ 1) (MN : m ≤ n) :
    let q:=(n+1)/(m+1)
    let r:=(n+1)%(m+1)
    let g:=erasedGain p (n+1) (m+1) q r
    (∃ (E : Fin (n+1)→Fin (m+1)→ℝ) (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ),
      (∀ k z,0 ≤ E k z)∧(∀ k,∑ z,E k z=1)∧(∀ z,0 ≤ B z)∧(∑ z,B z=1)∧
      (∀ z k,0 ≤ D z k)∧(∀ z,∑ k,D z k=1)∧∀ k,g ≤ noisyCorrect p E B D k) ∧
    (∀ (E : Fin (n+1)→Fin (m+1)→ℝ) (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ),
      (∀ k z,0 ≤ E k z)→(∀ k,∑ z,E k z=1)→(∀ z,0 ≤ B z)→(∑ z,B z=1)→
      (∀ z k,0 ≤ D z k)→(∀ z,∑ k,D z k=1)→∃ k,noisyCorrect p E B D k≤g) := by
  classical
  dsimp only
  let q:=(n+1)/(m+1)
  let r:=(n+1)%(m+1)
  let g:=erasedGain p (n+1) (m+1) q r
  have H : n+1=(m+1)*q+r := (Nat.div_add_mod _ _).symm
  have R : r < m+1 := Nat.mod_lt _ (by omega)
  have Q : 0 < q := Nat.div_pos (by omega) (by omega)
  obtain ⟨G,A,B⟩ := gain_constraints p P PU (n+1) (m+1) q r (by omega) (by omega)
  constructor
  · apply balanced_achieve p g P PU G q r Q H R
    · exact_mod_cast A
    · exact_mod_cast B
  · intro E B D EN ES BN BS DN DS
    obtain ⟨k,_,hk⟩ := exists_min_image (univ : Finset (Fin (n+1))) (noisyCorrect p E B D) (by simp)
    let v:=noisyCorrect p E B D k
    have VG : ∀ j,v ≤ noisyCorrect p E B D j := fun j=>hk j (mem_univ j)
    have V0 : 0 ≤ v := by
      unfold v noisyCorrect correct
      exact add_nonneg (mul_nonneg P (sum_nonneg fun z _=>mul_nonneg (EN k z) (DN z k)))
        (mul_nonneg (by linarith) (erasedCorrect_nonneg B D BN DN k))
    obtain ⟨e,OV⟩ := cell_overload p v P PU E B D EN ES BN BS DN DS VG
    obtain ⟨X,Y⟩ := overload_necessity p v P PU V0 (n+1) (m+1) q r H R.le (fun z=>(cell e z).card) (cell_card_sum e) OV
    exact ⟨k,gain_maximal p v (n+1) (m+1) q r (by omega) X Y⟩

#print axioms gain_constraints
#print axioms gain_maximal
#print axioms erased_private_exact
end
end DecisionStoppingErasedAdvice
