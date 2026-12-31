import MathProofs.DecisionStoppingErasedBalanced
namespace DecisionStoppingErasedAdvice
open Finset DecisionStoppingAdvice
noncomputable section
variable {n m : ℕ}

theorem allocate_erasure (p : ℝ) (PU : p ≤ 1) (u : Fin (m+1)→ℝ)
    (UN : ∀ z,0 ≤ u z) (U : ∑ z,u z ≤ 1-p) :
    ∃ B : Fin (m+1)→ℝ,(∀ z,0 ≤ B z) ∧ (∑ z,B z=1) ∧ ∀ z,u z ≤ (1-p)*B z := by
  have M : 0 < (m+1:ℝ) := by positivity
  by_cases H : p=1
  · subst p
    have T (z : Fin (m+1)) : u z ≤ 0 := by
      have V := single_le_sum (f:=u) (fun z _=>UN z) (mem_univ z)
      linarith
    refine ⟨fun _=>1/(m+1:ℝ),fun _=>by positivity,?_,fun z=>by simp;exact T z⟩
    simp;field_simp
  · have Q : 0 < 1-p := sub_pos.mpr (lt_of_le_of_ne PU H)
    let v := (1-p-∑ z,u z)/(m+1:ℝ)
    have V : 0 ≤ v := div_nonneg (by linarith) M.le
    let B := fun z=>(u z+v)/(1-p)
    refine ⟨B,fun z=>div_nonneg (add_nonneg (UN z) V) Q.le,?_,?_⟩
    · unfold B
      rw [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul];simp only [card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
      apply (div_eq_iff Q.ne').2
      unfold v;field_simp
    · intro z
      unfold B
      rw [mul_div_cancel₀ _ Q.ne']
      linarith

theorem cell_decoder (p g : ℝ) (P : 0 ≤ p) (PU : p ≤ 1)
    (e : Fin (n+1)→Fin (m+1)) (N : ∀ z,0 < (cell e z).card)
    (H : ∑ z,max 0 (g*((cell e z).card:ℝ)-p) ≤ 1-p) :
    ∃ (E : Fin (n+1)→Fin (m+1)→ℝ) (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ),
      (∀ k z,0 ≤ E k z)∧(∀ k,∑ z,E k z=1)∧(∀ z,0 ≤ B z)∧(∑ z,B z=1)∧
      (∀ z k,0 ≤ D z k)∧(∀ z,∑ k,D z k=1)∧∀ k,g ≤ noisyCorrect p E B D k := by
  classical
  obtain ⟨B,BN,BS,HB⟩ := allocate_erasure p PU (fun z=>max 0 (g*((cell e z).card:ℝ)-p)) (fun z=>le_max_left _ _) H
  let E : Fin (n+1)→Fin (m+1)→ℝ := fun k z=>if z=e k then 1 else 0
  let D : Fin (m+1)→Fin (n+1)→ℝ := fun z k=>if e k=z then 1/((cell e z).card:ℝ) else 0
  have N' (z : Fin (m+1)) : 0 < ((cell e z).card:ℝ) := by exact_mod_cast N z
  refine ⟨E,B,D,?_,?_,BN,BS,?_,?_,?_⟩
  · intro k z;unfold E;split <;> norm_num
  · intro k;simp [E]
  · intro z k;unfold D;split <;> positivity
  · intro z
    unfold D
    rw [sum_ite,sum_const,sum_const_zero,add_zero]
    change (cell e z).card • (1/((cell e z).card:ℝ))=1
    rw [nsmul_eq_mul];field_simp [(N' z).ne']
  · intro k
    have Q : correct E D k=1/((cell e (e k)).card:ℝ) := by
      unfold correct
      rw [sum_eq_single (e k)]
      · simp [E,D]
      · intro z _ hz;simp [E,hz]
      · simp
    have R : erasedCorrect B D k=B (e k)/((cell e (e k)).card:ℝ) := by
      unfold erasedCorrect
      rw [sum_eq_single (e k)]
      · simp [D,div_eq_mul_inv]
      · intro z _ hz;simp [D,Ne.symm hz]
      · simp
    rw [noisyCorrect,Q,R, mul_one_div,←mul_div_assoc,←add_div]
    apply (le_div_iff₀ (N' (e k))).2
    have U := (le_max_right 0 (g*((cell e (e k)).card:ℝ)-p)).trans (HB (e k))
    linarith

theorem balanced_achieve (p g : ℝ) (P : 0 ≤ p) (PU : p ≤ 1) (G : 0 ≤ g)
    (q r : ℕ) (Q : 0 < q) (H : n+1=(m+1)*q+r) (R : r < m+1)
    (A : g*(n+1:ℝ) ≤ p*(m+1)+(1-p)) (B : (r:ℝ)*(g*(q+1)-p) ≤ 1-p) :
    ∃ (E : Fin (n+1)→Fin (m+1)→ℝ) (B : Fin (m+1)→ℝ) (D : Fin (m+1)→Fin (n+1)→ℝ),
      (∀ k z,0 ≤ E k z)∧(∀ k,∑ z,E k z=1)∧(∀ z,0 ≤ B z)∧(∑ z,B z=1)∧
      (∀ z k,0 ≤ D z k)∧(∀ z,∑ k,D z k=1)∧∀ k,g ≤ noisyCorrect p E B D k := by
  have N (z : Fin (m+1)) : 0 < (cell (balanceAssign (n:=n) (m:=m)) z).card := by
    rw [balanced_card H R z];unfold balanceSize;omega
  exact cell_decoder p g P PU _ N (balanced_overload_bound p g P PU G H R A B)

#print axioms allocate_erasure
#print axioms cell_decoder
#print axioms balanced_achieve
end
end DecisionStoppingErasedAdvice
