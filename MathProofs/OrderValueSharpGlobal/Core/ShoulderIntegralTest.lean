import MathProofs.OrderValueSharpGlobal.Core.ShoulderIntegralMiddle
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

/-- All 1-Lipschitz tests of the middle integrable offer are close to
the binary law with the same mean. -/
theorem integral_shoulder_middle_test
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (hab : integralStage P X 0 ≤ integralStage Q Y 0)
    (hbc : integralStage Q Y 0 ≤ integralStage S Z 0)
    (hc : integralStage S Z 0=1)
    (root : FlexibleCoverBox unit)
    (near : -(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z))) <
      ((1:ℝ)/2^40)*(1/25)^2) (f : ℝ→ℝ) (lip : ∀ s t, |f s-f t|≤|s-t|) :
    let a:=integralStage P X 0
    let b:=integralStage Q Y 0
    let c:=1+a/2
    let q:=(b-a)/(c-a)
    |(∫ y,f (Y y) ∂Q)-((1-q)*f a+q*f c)| ≤
      2*(789*(2:ℝ)^40+180)*
      (-(12*(rF (integralStage P X) (integralStage Q Y) (integralStage S Z)-
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z))-
        exactK*(3*hF (integralStage P X) (integralStage Q Y) (integralStage S Z)))) := by
  dsimp only
  let a:=integralStage P X 0
  let c:=1+a/2
  have ac : a<c := by dsimp [a,c]; linarith only [hab,hbc,hc]
  have H := integral_shoulder_interpolation Q Y hy iy ac f lip
  dsimp only at H
  have E : (∫ y,Y y ∂Q)=integralStage Q Y 0 := by
    unfold integralStage
    apply integral_congr_ae
    filter_upwards [py] with y q
    exact (max_eq_left q).symm
  rw [E] at H
  have D := integral_shoulder_middle_distance P Q S X Y Z hx hy hz ix iy iz px py pz hab hbc hc root near
  dsimp only at D
  nlinarith only [H,D]

#print axioms integral_shoulder_middle_test
end
end SharpIntervals
