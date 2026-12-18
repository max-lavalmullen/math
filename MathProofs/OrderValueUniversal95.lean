import MathProofs.OrderValueTighterCertificate
import MathProofs.TighterCertificate19
import MathProofs.OrderValueLimit

namespace OrderValue
open OrderValueDyadic

theorem policy_three_19_over_20 {n m k : ℕ} (X : Law n) (Y : Law m) (Z : Law k) :
    (19/20 : ℝ)*value (revealedThreeTree X Y Z) ≤ value (hiddenThreeTree X Y Z) := by
  have H := policy_from_tight_packet X Y Z (N:=19) (M:=4) (by norm_num) (by norm_num) complete19
  norm_num at H ⊢
  exact H

theorem integral_three_19_over_20 {Ω Ξ Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : MeasureTheory.Measure Ω) (Q : MeasureTheory.Measure Ξ) (S : MeasureTheory.Measure Γ)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q] [MeasureTheory.IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : MeasureTheory.Integrable X P) (iy : MeasureTheory.Integrable Y Q) (iz : MeasureTheory.Integrable Z S)
    (px : ∀ ω, 0 ≤ X ω) (py : ∀ ω, 0 ≤ Y ω) (pz : ∀ ω, 0 ≤ Z ω) :
    (19/20 : ℝ) * rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ≤
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) :=
  integral_inequality_of_finite P Q S X Y Z hx hy hz ix iy iz px py pz (by norm_num)
    (fun {_ _ _} => policy_three_19_over_20)

#print axioms integral_three_19_over_20
#print axioms policy_three_19_over_20
end OrderValue
