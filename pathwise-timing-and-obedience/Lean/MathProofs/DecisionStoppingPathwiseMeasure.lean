import MathProofs.DecisionStoppingJointVariation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace DecisionStoppingPathwiseTransfer
noncomputable section
open MeasureTheory Finset
variable {X : Type*} [MeasurableSpace X]

/-- A pointwise common transfer grants the same bound under any
probability measure for which the two payoffs are integrable. -/
theorem integrated_loss (μ : Measure X) [IsProbabilityMeasure μ]
    (F G : X → ℝ) (FI : Integrable F μ) (GI : Integrable G μ)
    (g : ℝ) (H : ∀ᵐ x ∂μ, F x-G x≤g) :
    (∫ x,F x ∂μ)-(∫ x,G x ∂μ)≤g := by
  rw [← integral_sub FI GI]
  calc
    _ ≤ ∫ _ : X,g ∂μ := integral_mono_ae (FI.sub GI) (integrable_const g) H
    _ = g := by simp

theorem integrated_bounded_fee_transfer {A : Type*} [Fintype A]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ) (L C : ℝ) (LP : 0 ≤ L) (CP : 0 < C)
    (W : Fin (n+1) → A → X → ℝ) (b : A → ℝ) (u : X → A → ℝ)
    (c : X → Fin (n+1) → ℝ) (M : X → ℝ)
    (H : ∀ i a x, 0 ≤ W i a x) (T : ∀ x, ∑ i, stopMass W i x = 1)
    (U : ∀ x a, u x a ≤ M x) (B : ∀ x, M x - L ≤ ∑ a, b a * u x a)
    (CN : ∀ x i, 0 ≤ c x i) (CB : ∀ x i, c x i ≤ C) (CM : ∀ x, Monotone (c x))
    (FI : Integrable (adaptiveNet W u c) μ)
    (GI : Integrable (fun x => ∑ j, geoDate (L/C) j * fixedNet W b u c j x) μ) :
    (∫ x,adaptiveNet W u c x ∂μ) -
      (∫ x,(∑ j, geoDate (L/C) j * fixedNet W b u c j x) ∂μ) ≤ C*(1-1/geoSum (L/C) n) := by
  apply integrated_loss μ _ _ FI GI
  exact Filter.Eventually.of_forall (bounded_fee_transfer n L C LP CP W b u c M H T U B CN CB CM)

theorem integrated_reward_fee_transfer (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ) (a b C : ℝ) (AN : 0 ≤ a) (P : 0 < b+C)
    (v c w : Fin (n+1) → X → ℝ)
    (H : DirectionalBounds a b v)
    (CN : ∀ i x, 0 ≤ c i x) (CB : ∀ i x, c i x ≤ C)
    (CM : ∀ x, Monotone fun i => c i x)
    (WN : ∀ i x, 0 ≤ w i x) (WT : ∀ x, ∑ i, w i x = 1)
    (FI : Integrable (fun x => ∑ i, w i x*(v i x-c i x)) μ)
    (GI : Integrable (fun x => ∑ j, geoDate (a/(b+C)) j*(v j x-c j x)) μ) :
    (∫ x,(∑ i, w i x*(v i x-c i x)) ∂μ) -
      (∫ x,(∑ j, geoDate (a/(b+C)) j*(v j x-c j x)) ∂μ) ≤
      (b+C)*(1-1/geoSum (a/(b+C)) n) := by
  apply integrated_loss μ _ _ FI GI
  exact Filter.Eventually.of_forall (reward_fee_transfer n a b C AN P v c w H CN CB CM WN WT)

#print axioms integrated_loss
#print axioms integrated_bounded_fee_transfer
#print axioms integrated_reward_fee_transfer
end
end DecisionStoppingPathwiseTransfer
