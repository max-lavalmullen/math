import MathProofs.OrderValueUniversal95
import MathProofs.OrderValueRareShiftAENonneg

namespace OrderValue
open MeasureTheory

theorem integral_three_19_over_20_ae {Ω Ξ Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ ω ∂P, 0 ≤ X ω) (py : ∀ᵐ ω ∂Q, 0 ≤ Y ω) (pz : ∀ᵐ ω ∂S, 0 ≤ Z ω) :
    (19/20 : ℝ) * rF (integralStage P X) (integralStage Q Y) (integralStage S Z) ≤
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  have mx : X =ᵐ[P] fun x => max (X x) 0 := by
    filter_upwards [px] with x h
    exact (max_eq_left h).symm
  have my : Y =ᵐ[Q] fun y => max (Y y) 0 := by
    filter_upwards [py] with y h
    exact (max_eq_left h).symm
  have mz : Z =ᵐ[S] fun z => max (Z z) 0 := by
    filter_upwards [pz] with z h
    exact (max_eq_left h).symm
  have h := integral_three_19_over_20 P Q S _ _ _
    (hx.max measurable_const) (hy.max measurable_const) (hz.max measurable_const)
    (ix.congr mx) (iy.congr my) (iz.congr mz)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)
  simpa only [integralStage_nonneg_version P X px, integralStage_nonneg_version Q Y py,
    integralStage_nonneg_version S Z pz] using h

#print axioms integral_three_19_over_20_ae
end OrderValue
