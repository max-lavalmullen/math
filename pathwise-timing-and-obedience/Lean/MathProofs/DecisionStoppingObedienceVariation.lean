import MathProofs.DecisionStoppingObedienceHistory
import MathProofs.DecisionStoppingRewardVariation
namespace DecisionStoppingObedienceCliff
noncomputable section
open Finset DecisionStoppingPathwiseTransfer

def senderParam (a b : ℝ) (z : Fin 7) : ℝ :=
  if z.val=0 then 1-a else if z.val≤2 then 1 else 1-b

theorem senderParam_oracle (a b : ℝ) (AN : 0 ≤ a) (AU : a ≤ 1)
    (BN : 0 ≤ b) (BU : b ≤ 1) :
    (∀ z, 0 ≤ senderParam a b z ∧ senderParam a b z ≤ 1) ∧
    (∀ z, senderParam a b z ≤ senderParam a b 1) := by
  constructor
  · intro z; unfold senderParam; split_ifs <;> constructor <;> linarith
  · intro z; unfold senderParam; norm_num; split_ifs <;> linarith

theorem senderParam_values (a b : ℝ) (s : Fin 2 × Fin 2) :
    senderParam a b 0 = 1-a ∧ senderParam a b (middleBest s.1) = 1 ∧
      senderParam a b (afterBest s) = 1-b := by
  obtain ⟨x,y⟩ := s
  fin_cases x <;> fin_cases y <;> norm_num [senderParam,middleBest,afterBest]

theorem phaseBest_observable {I : Type*} [LinearOrder I]
    (k j : I) (s t : Fin 2 × Fin 2) (H : t ∈ phaseFiber k j s) :
    phaseBest k j s = phaseBest k j t := by
  unfold phaseFiber at H
  unfold phaseBest
  split_ifs at * with h e
  · rfl
  · have E : t.1 = s.1 := (mem_filter.mp H).2
    rw [E]
  · have E : t = s := mem_singleton.mp H
    rw [E]

theorem phaseBest_is_best {I : Type*} [Fintype I] [LinearOrder I]
    (k j : I) (s : Fin 2 × Fin 2) (z : Fin 7) :
    phaseReceiver k j s z ≤ phaseReceiver k j s (phaseBest k j s) := by
  by_cases E : z=phaseBest k j s
  · rw [E]
  · exact (phaseBest_unique k j s z E).le

theorem phaseParam_welfare (a b : ℝ) {n : ℕ} (k j : Fin (n+1)) (s : Fin 2 × Fin 2) :
    senderParam a b (phaseBest k j s) = peakProfile a b j k := by
  obtain ⟨E,F,G⟩ := senderParam_values a b s
  unfold phaseBest peakProfile feeGame
  rcases lt_trichotomy j k with h|h|h
  · simp [h,E]
  · subst j; simp [F]
  · simp [not_lt.mpr h.le, ne_of_gt h, h,G]

/-- Any obedient randomized rule has exactly the unique best-response
welfare, including all ties of probability zero. -/
theorem obedient_mixture_exact (a b : ℝ) {n : ℕ} (k j : Fin (n+1))
    (s : Fin 2 × Fin 2) (Q : Fin 7 → ℝ)
    (QN : ∀ z, 0 ≤ Q z) (QT : ∑ z, Q z = 1)
    (H : ∀ z, 0 < Q z → ∀ z', phaseReceiver k j s z' ≤ phaseReceiver k j s z) :
    ∑ z, Q z * senderParam a b z = peakProfile a b j k := by
  classical
  have E : ∀ z, z ≠ phaseBest k j s → Q z=0 := by
    intro z h
    by_contra Z
    have P : 0 < Q z := lt_of_le_of_ne (QN z) (Ne.symm Z)
    exact (not_lt_of_ge (H z P (phaseBest k j s))) (phaseBest_unique k j s z h)
  calc
    _ = ∑ z, Q z * senderParam a b (phaseBest k j s) := by
      apply sum_congr rfl; intro z _
      by_cases h : z=phaseBest k j s
      · rw [h]
      · rw [E z h,zero_mul,zero_mul]
    _ = _ := by rw [← sum_mul, QT, one_mul, phaseParam_welfare]

/-- Sharpness of the two-sided variation theorem in an actual finite
public-obedience model: every independent observation date, and every
obedient mixture at that date, has exactly the same expected welfare. -/
theorem phaseParam_fixed_exact (a b : ℝ) (AN : 0 ≤ a) (BP : 0 < b) (n : ℕ)
    (j : Fin (n+1)) (Q : Fin (n+1) → (Fin 2 × Fin 2) → Fin 7 → ℝ)
    (QN : ∀ k s z, 0 ≤ Q k s z) (QT : ∀ k s, ∑ z,Q k s z=1)
    (H : ∀ k s z, 0 < Q k s z → ∀ z', phaseReceiver k j s z' ≤ phaseReceiver k j s z) :
    (∑ k, geoDate (a/b) k.rev * ((∑ s, ∑ z, Q k s z * senderParam a b z)/4)) =
      1 - b*(1-1/geoSum (a/b) n) := by
  have E (k : Fin (n+1)) (s : Fin 2 × Fin 2) :=
    obedient_mixture_exact a b k j s (Q k s) (QN k s) (QT k s) (H k s)
  have T (k : Fin (n+1)) :
      ((∑ s : Fin 2 × Fin 2, ∑ z, Q k s z * senderParam a b z)/4) =
        peakProfile a b j k := by
    simp_rw [E]
    simp [sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    <;> ring
  simp_rw [T]
  exact peakProfile_exact a b AN BP n j

theorem phaseParam_adaptive_exact (a b : ℝ) (AN : 0 ≤ a) (BP : 0 < b) (n : ℕ) :
    ∑ k : Fin (n+1), geoDate (a/b) k.rev *
      ((∑ s : Fin 2 × Fin 2, senderParam a b (phaseBest k k s))/4) = 1 := by
  obtain ⟨_,_,_,QT,_,_⟩ := geometric_date_saddle a b AN BP n
  simp_rw [phaseParam_welfare]
  simp only [peakProfile,feeGame,lt_irrefl,if_false,sub_zero,sum_const,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  norm_num
  exact QT

#print axioms senderParam_oracle
#print axioms phaseBest_observable
#print axioms phaseBest_is_best
#print axioms phaseParam_welfare
#print axioms obedient_mixture_exact
#print axioms phaseParam_fixed_exact
#print axioms phaseParam_adaptive_exact
end
end DecisionStoppingObedienceCliff
