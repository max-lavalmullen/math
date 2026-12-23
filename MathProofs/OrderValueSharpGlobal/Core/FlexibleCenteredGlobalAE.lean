import MathProofs.OrderValueSharpGlobal.Core.FlexibleCenteredGlobal
import MathProofs.OrderValueThreeFourPoint

namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

/-- All integrable almost-surely nonnegative triples, conditional only on
a finished mixed cover. Sorting is already handled by the finite theorem. -/
theorem integral_mixed_sharp_ae_flexible (root : FlexibleCoverBox unit)
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z) :
    ((267+4*Real.sqrt 102)/321)*rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ≤
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  obtain ⟨A,B,C,_,_,_,H,R⟩ := integral_three_exact_four_point_ae P Q S X Y Z hx hy hz ix iy iz px py pz
  rw [←H,←R,hF_stop,rF_stop,←sharp_candidate_retention_constant]
  exact all_mixed_sharp_policy_flexible A B C root

#print axioms integral_mixed_sharp_ae_flexible
end
end SharpIntervals
