import MathProofs.DecisionStoppingObedienceVariation
import MathProofs.DecisionStoppingBoundedFeeActual
namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset

theorem net_directional {X : Type*} {n : ℕ} (a b C : ℝ)
    (v c : Fin (n+1) → X → ℝ)
    (H : DirectionalBounds a b v)
    (CN : ∀ i x, 0 ≤ c i x) (CB : ∀ i x, c i x ≤ C)
    (CM : ∀ x, Monotone fun i => c i x) :
    DirectionalBounds a (b+C) (fun i x => v i x-c i x) := by
  intro i j x
  have E := H i j x
  rcases lt_trichotomy j i with h|h|h
  · have C' := CM x h.le
    simp [h] at E ⊢
    linarith
  · subst j
    simp
  · simp [h, not_lt.mpr h.le] at E ⊢
    linarith [CN i x, CB j x]

theorem reward_fee_transfer {X : Type*} (n : ℕ) (a b C : ℝ)
    (AN : 0 ≤ a) (P : 0 < b+C)
    (v c w : Fin (n+1) → X → ℝ)
    (H : DirectionalBounds a b v)
    (CN : ∀ i x, 0 ≤ c i x) (CB : ∀ i x, c i x ≤ C)
    (CM : ∀ x, Monotone fun i => c i x)
    (WN : ∀ i x, 0 ≤ w i x) (WT : ∀ x, ∑ i, w i x = 1) (x : X) :
    (∑ i, w i x*(v i x-c i x)) -
      ∑ j, geoDate (a/(b+C)) j*(v j x-c j x) ≤ (b+C)*(1-1/geoSum (a/(b+C)) n) :=
  reward_variation_transfer n a (b+C) AN P _ w
    (net_directional a b C v c H CN CB CM) WN WT x

theorem peak_fee_exact (a b C : ℝ) {n : ℕ} (j k : Fin (n+1)) :
    peakProfile a b j k - jumpFee C k j = peakProfile a (b+C) j k := by
  unfold peakProfile feeGame jumpFee
  split_ifs <;> first | linarith | omega

#print axioms net_directional
#print axioms reward_fee_transfer
#print axioms peak_fee_exact

end
end DecisionStoppingPathwiseTransfer

namespace DecisionStoppingObedienceCliff
noncomputable section
open Finset DecisionStoppingPathwiseTransfer

/-- With late fees and the obedience cliff combined, every independent
date remains exactly the same distance below the adaptive peak. -/
theorem joint_fixed_exact (a b C : ℝ) (AN : 0 ≤ a) (P : 0 < b+C) (n : ℕ)
    (j : Fin (n+1)) (Q : Fin (n+1) → (Fin 2 × Fin 2) → Fin 7 → ℝ)
    (QN : ∀ k s z, 0 ≤ Q k s z) (QT : ∀ k s, ∑ z,Q k s z=1)
    (H : ∀ k s z, 0 < Q k s z → ∀ z', phaseReceiver k j s z' ≤ phaseReceiver k j s z) :
    (∑ k, geoDate (a/(b+C)) k.rev *
      (((∑ s, ∑ z, Q k s z * senderParam a b z)/4)-jumpFee C k j)) =
        1-(b+C)*(1-1/geoSum (a/(b+C)) n) := by
  have E (k : Fin (n+1)) (s : Fin 2 × Fin 2) :=
    obedient_mixture_exact a b k j s (Q k s) (QN k s) (QT k s) (H k s)
  have T (k : Fin (n+1)) :
      ((∑ s : Fin 2 × Fin 2, ∑ z, Q k s z * senderParam a b z)/4) =
        peakProfile a b j k := by
    simp_rw [E]
    simp [sum_const,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    <;> ring
  simp_rw [T, peak_fee_exact]
  exact peakProfile_exact a (b+C) AN P n j

theorem joint_adaptive_exact (a b C : ℝ) (AN : 0 ≤ a) (P : 0 < b+C) (n : ℕ) :
    ∑ k : Fin (n+1), geoDate (a/(b+C)) k.rev *
      (((∑ s : Fin 2 × Fin 2, senderParam a b (phaseBest k k s))/4)-jumpFee C k k) = 1 := by
  obtain ⟨_,_,_,QT,_,_⟩ := geometric_date_saddle a (b+C) AN P n
  simp_rw [phaseParam_welfare]
  simp only [peakProfile,feeGame,jumpFee,lt_irrefl,if_false,sub_zero,sum_const,
    Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  norm_num
  exact QT

#print axioms joint_fixed_exact
#print axioms joint_adaptive_exact
end
end DecisionStoppingObedienceCliff
