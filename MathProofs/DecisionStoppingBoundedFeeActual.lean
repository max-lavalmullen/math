import MathProofs.DecisionStoppingPathwiseSharp
import MathProofs.DecisionStoppingGeometricDateGame

namespace DecisionStoppingPathwiseTransfer
noncomputable section
open Finset

theorem bounded_fee_transfer {X A : Type*} [Fintype A]
    (n : ℕ) (L C : ℝ) (LP : 0 ≤ L) (CP : 0 < C)
    (W : Fin (n+1) → A → X → ℝ) (b : A → ℝ) (u : X → A → ℝ)
    (c : X → Fin (n+1) → ℝ) (M : X → ℝ)
    (H : ∀ i a x, 0 ≤ W i a x) (T : ∀ x, ∑ i, stopMass W i x = 1)
    (U : ∀ x a, u x a ≤ M x) (B : ∀ x, M x - L ≤ ∑ a, b a * u x a)
    (CN : ∀ x i, 0 ≤ c x i) (CB : ∀ x i, c x i ≤ C) (CM : ∀ x, Monotone (c x))
    (x : X) :
    adaptiveNet W u c x - ∑ j, geoDate (L/C) j * fixedNet W b u c j x ≤
      C*(1-1/geoSum (L/C) n) := by
  obtain ⟨AN,AT,_,_,UP,_⟩ := geometric_date_saddle L C LP CP n
  apply lottery_transfer W b u c L M H T U B (geoDate (L/C)) AN AT
  intro y i
  calc
    _ ≤ ∑ j, geoDate (L/C) j * feeGame L C j i :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bounded_fee_envelope L C (c y) (CN y) (CB y) (CM y) j i) (AN j)
    _ = _ := UP i

theorem bounded_fee_sharp {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (n : ℕ) (L C : ℝ) (LP : 0 ≤ L) (CP : 0 < C)
    (p : S → ℝ) (PN : ∀ s, 0 ≤ p s) (PT : ∑ s, p s = 1)
    (u : S → A → ℝ) (M : S → ℝ)
    (U : ∀ s a, u s a ≤ M s)
    (Blind : ∀ a, ∑ s, p s * u s a ≤ (∑ s, p s * M s) - L)
    (oracle : S → A) (Oracle : ∀ s, u s (oracle s) = M s)
    (α : Fin (n+1) → ℝ) (AN : ∀ j, 0 ≤ α j) (AT : ∑ j, α j = 1)
    (Q : Fin (n+1) → A → Fin (n+1) × S → ℝ)
    (AQ : ∀ j a x, 0 ≤ Q j a x) (TQ : ∀ j x, ∑ a, Q j a x = 1)
    (HQ : ∀ j a x y, erasureHistory id j x y → Q j a x = Q j a y) :
    let q := fun k : Fin (n+1) => geoDate (L/C) k.rev
    C*(1-1/geoSum (L/C) n) ≤
      (∑ d, q d * ∑ s, p s *
        adaptiveNet (erasureRule id oracle) (fun x => u x.2) (fun x => jumpFee C x.1) (d,s)) -
      ∑ j, α j * ∑ d, q d *
        ((∑ s, p s * ∑ a, Q j a (d,s) * u s a) - jumpFee C d j) := by
  dsimp only
  obtain ⟨_,_,QN,QT,_,LO⟩ := geometric_date_saddle L C LP CP n
  apply erasure_exact_gap id (jumpFee C) p PN PT u M L U Blind oracle Oracle
    (fun k => geoDate (L/C) k.rev) QN QT _ _ α AN AT Q AQ TQ HQ
  intro j
  simp_rw [id_eq, jumpFee_exact]
  exact le_of_eq (LO j).symm

#print axioms bounded_fee_transfer
#print axioms bounded_fee_sharp
end
end DecisionStoppingPathwiseTransfer
