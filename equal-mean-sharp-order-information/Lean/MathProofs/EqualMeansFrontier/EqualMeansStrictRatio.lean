import MathProofs.EqualMeansFrontier.EqualMeansStrictCertificate
import MathProofs.OrderValueEqualMeansCertifiedCore
namespace OrderValue
open MeasureTheory
noncomputable section

/-- At the candidate equal-mean sharp guarantee, every positive-mean integrable
triple is strictly above the limiting ratio, conditional on the global cover. -/
theorem equal_frontier_integrable_strict_from_tensor
    (cov : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor)
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P,0≤X x) (py : ∀ᵐ x ∂Q,0≤Y x) (pz : ∀ᵐ x ∂S,0≤Z x)
    (mp : 0 < integralStage P X 0) (ab : integralStage Q Y 0=integralStage P X 0)
    (ac : integralStage S Z 0=integralStage P X 0) :
    ((26+8*Real.sqrt 34)/75)*rF (integralStage P X) (integralStage Q Y) (integralStage S Z) <
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  have H := equal_integrable_positive_mean_strict_from_classification
    (equal_mean_classification_from_tensor cov) P Q S X Y Z hx hy hz ix iy iz px py pz mp ab ac
  rw [←equal_frontier_retention_constant,div_mul_eq_mul_div]
  exact (div_lt_iff₀ (by linarith [equalFrontier_lambda_range.1])).2
    (by simpa only [mul_comm (hF (integralStage P X) (integralStage Q Y) (integralStage S Z))] using H)

#print axioms equal_frontier_integrable_strict_from_tensor
end
end OrderValue
