import MathProofs.DecisionStoppingAdviceFinal
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice DecisionStoppingPathwiseTransfer
noncomputable section
variable {n m : ℕ}

def erasedCorrect (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :=
  ∑ z,B z*D z k

def noisyCorrect (p : ℝ) (E : Fin (n+1)→Fin (m+1)→ℝ)
    (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ) (k : Fin (n+1)) :=
  p*correct E D k+(1-p)*erasedCorrect B D k

theorem erasedCorrect_nonneg (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ)
    (BN : ∀ z,0 ≤ B z) (DN : ∀ z k,0 ≤ D z k) (k : Fin (n+1)) :
    0 ≤ erasedCorrect B D k := sum_nonneg fun z _=>mul_nonneg (BN z) (DN z k)

theorem erasedCorrect_sum (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ)
    (BS : ∑ z,B z=1) (DS : ∀ z,∑ k,D z k=1) :
    ∑ k,erasedCorrect B D k=1 := by
  unfold erasedCorrect
  rw [sum_comm]
  simp_rw [←mul_sum,DS,mul_one];exact BS

theorem noisy_sum_bound (p : ℝ) (P : 0 ≤ p)
    (E : Fin (n+1)→Fin (m+1)→ℝ) (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ)
    (EN : ∀ k z,0 ≤ E k z) (ES : ∀ k,∑ z,E k z=1)
    (BS : ∑ z,B z=1) (DN : ∀ z k,0 ≤ D z k) (DS : ∀ z,∑ k,D z k=1) :
    ∑ k,noisyCorrect p E B D k ≤ p*(m+1)+(1-p) := by
  unfold noisyCorrect
  rw [sum_add_distrib,←mul_sum,←mul_sum,erasedCorrect_sum B D BS DS,mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (correct_sum_bound E D EN ES DN DS) P) _

def cell (e : Fin (n+1)→Fin (m+1)) (z : Fin (m+1)) := univ.filter (fun k=>e k=z)

theorem cell_card_sum (e : Fin (n+1)→Fin (m+1)) : ∑ z,(cell e z).card=n+1 := by
  simpa [cell] using (Finset.card_eq_sum_card_fiberwise (f:=e) (s:=univ) (t:=univ)
     (fun _ _=>mem_univ _)).symm

theorem cell_mass_sum (e : Fin (n+1)→Fin (m+1)) (w : Fin (n+1)→ℝ) :
    ∑ z,∑ k∈cell e z,w k=∑ k,w k := by
  unfold cell;exact sum_fiberwise univ e w

/-- Private randomization on the revealed branch can be replaced by the
best symbol at each observed type; the erased branch is common to all. -/
theorem noisy_derandomize (E : Fin (n+1)→Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ)
    (EN : ∀ k z,0 ≤ E k z) (ES : ∀ k,∑ z,E k z=1) :
    ∃ e : Fin (n+1)→Fin (m+1),∀ k,correct E D k≤D (e k) k := by
  classical
  have H (k : Fin (n+1)) : ∃ z : Fin (m+1),∀ v,D v k≤D z k := by
    obtain ⟨z,_,h⟩ := exists_max_image (univ : Finset (Fin (m+1))) (fun z=>D z k) (by simp)
    exact ⟨z,fun v=>h v (mem_univ _)⟩
  choose e he using H
  refine ⟨e,fun k=>?_⟩
  unfold correct
  calc
    _ ≤ ∑ z,E k z*D (e k) k := sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (he k z) (EN k z)
    _ = _ := by rw [←sum_mul,ES,one_mul]

theorem cell_overload (p g : ℝ) (P : 0 ≤ p) (PU : p ≤ 1)
    (E : Fin (n+1)→Fin (m+1)→ℝ) (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ)
    (EN : ∀ k z,0 ≤ E k z) (ES : ∀ k,∑ z,E k z=1)
    (BN : ∀ z,0 ≤ B z) (BS : ∑ z,B z=1) (DN : ∀ z k,0 ≤ D z k) (DS : ∀ z,∑ k,D z k=1)
    (G : ∀ k,g ≤ noisyCorrect p E B D k) :
    ∃ e : Fin (n+1)→Fin (m+1),
      ∑ z,max 0 (g*((cell e z).card:ℝ)-p) ≤ 1-p := by
  classical
  obtain ⟨e,he⟩ := noisy_derandomize E D EN ES
  let w := erasedCorrect B D
  have W : ∀ k,0 ≤ w k := erasedCorrect_nonneg B D BN DN
  have V : ∑ k,w k=1 := erasedCorrect_sum B D BS DS
  have C (z : Fin (m+1)) : g*((cell e z).card:ℝ) ≤ p+(1-p)*∑ k∈cell e z,w k := by
    calc
      _ = ∑ k∈cell e z,g := by simp [mul_comm]
      _ ≤ ∑ k∈cell e z,(p*D z k+(1-p)*w k) := by
        apply sum_le_sum;intro k hk
        have hz : e k=z := (mem_filter.mp hk).2
        have h:=add_le_add_right (mul_le_mul_of_nonneg_left (he k) P) ((1-p)*w k)
        rw [hz] at h
        exact (G k).trans h
      _ = p*(∑ k∈cell e z,D z k)+(1-p)*∑ k∈cell e z,w k := by simp [sum_add_distrib,mul_sum]
      _ ≤ _ := by
        have T : ∑ k∈cell e z,D z k≤1 := by rw [←DS z];exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _=>DN z k
        have U:=mul_le_mul_of_nonneg_left T P
        linarith
  refine ⟨e,?_⟩
  calc
    _ ≤ ∑ z,(1-p)*∑ k∈cell e z,w k := by
      apply sum_le_sum;intro z _
      rw [max_le_iff]
      exact ⟨mul_nonneg (by linarith) (sum_nonneg fun k _=>W k),by linarith only [C z]⟩
    _ = _ := by rw [←mul_sum,cell_mass_sum,V,mul_one]

/-- For integer cell sizes, balanced sizes give the smallest total
positive overload. This certificate is valid for any coding architecture. -/
theorem overload_necessity (p g : ℝ) (P : 0 ≤ p) (PU : p ≤ 1) (G : 0 ≤ g)
    (N M q r : ℕ) (NM : N=M*q+r) (RM : r ≤ M)
    (a : Fin M→ℕ) (AS : ∑ z,a z=N)
    (H : ∑ z,max 0 (g*(a z:ℝ)-p) ≤ 1-p) :
    g*N≤p*M+(1-p) ∧ (r:ℝ)*(g*(q+1)-p) ≤ 1-p := by
  classical
  have E : (N:ℝ)=(M:ℝ)*q+r := by exact_mod_cast NM
  have S : ∑ z : Fin M,(a z:ℝ)=N := by exact_mod_cast AS
  have T : g*N-p*M≤1-p := by
    calc
      _ = ∑ z : Fin M, (g*(a z:ℝ)-p) := by simp [sum_sub_distrib,←mul_sum,S,mul_comm]
      _ ≤ _ := (sum_le_sum fun z _=>le_max_right 0 _).trans H
  constructor
  · linarith
  · by_cases Q : p ≤ g*q
    · have MR : (r:ℝ) ≤ M := by exact_mod_cast RM
      have U:=mul_le_mul_of_nonneg_right MR (sub_nonneg.mpr Q)
      rw [E] at T
      nlinarith only [T,U]
    · have Q' : g*q<p := lt_of_not_ge Q
      by_cases K : g*(q+1) ≤ p
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (sub_nonpos.mpr K)).trans (by linarith)
      · have K' : 0 ≤ g*(q+1)-p := by linarith
        have U (z : Fin M) : (g*(q+1)-p)*((a z:ℝ)-q) ≤ max 0 (g*(a z:ℝ)-p) := by
          by_cases h : a z ≤ q
          · exact (mul_nonpos_of_nonneg_of_nonpos K' (sub_nonpos.mpr (by exact_mod_cast h))).trans (le_max_left _ _)
          · have h' : (q:ℝ)+1≤a z := by exact_mod_cast (show q+1 ≤ a z by omega)
            have J := mul_nonneg (sub_nonneg.mpr Q'.le) (show 0 ≤ (a z:ℝ)-q-1 by linarith)
            exact (show _≤g*(a z:ℝ)-p by nlinarith only [J]).trans (le_max_right _ _)
        have W := (sum_le_sum fun z _=>U z).trans H
        have V : (∑ z : Fin M,(g*(q+1)-p)*((a z:ℝ)-q))=(g*(q+1)-p)*r := by
          rw [←mul_sum,sum_sub_distrib,S];simp [E] <;> ring
        rw [V] at W
        linarith

#print axioms erasedCorrect_sum
#print axioms noisy_sum_bound
#print axioms cell_overload
#print axioms overload_necessity
end
end DecisionStoppingErasedAdvice
