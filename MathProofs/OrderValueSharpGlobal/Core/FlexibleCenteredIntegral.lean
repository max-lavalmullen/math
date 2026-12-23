import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredScale
import MathProofs.OrderValueStableObservable

namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

theorem integral_stability_of_mixed_cover_flexible
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (root : FlexibleCoverBox unit) :
    let F := integralStage P X
    let G := integralStage Q Y
    let J := integralStage S Z
    F 0 ≤ G 0 → G 0 ≤ J 0 → 0 < J 0 →
    (4/(4+exactK))*rF F G J +
      (((1:ℝ)/2^40)/(12+3*exactK)) *
        stableObservable optimalA (F 0) (G 0) (J 0) (crossCaps F G J) ≤ hF F G J := by
  apply integral_stable_observable_bound P Q S X Y Z hx hy hz ix iy iz px py pz
  intro A B C hab hbc hc
  rw [stableObservable_law]
  convert scaled_stability_of_mixed_cover_flexible A B C hab hbc hc root using 1
  unfold scaledStabilityScore_flexible
  ring

#print axioms integral_stability_of_mixed_cover_flexible
end
end SharpIntervals
