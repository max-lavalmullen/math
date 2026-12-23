import MathProofs.OrderValueSharpGlobal.Core.ShoulderStability
import MathProofs.OrderValueObservableTransfer
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

/-- The extra mean stability result transfers exactly to all independent
almost-surely nonnegative integrable laws, with no tail approximation. -/
theorem integral_shoulder_near_optimal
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
    let delta := -(12*(rF F G J-hF F G J)-exactK*(3*hF F G J))
    F 0≤G 0 → G 0≤J 0 → J 0=1 → delta < ((1:ℝ)/2^40)*(1/25)^2 →
    |G 0-(1-F 0/2)|≤2*(5*(2:ℝ)^40+1)*delta := by
  exact integral_observable_transfer P Q S X Y Z hx hy hz ix iy iz px py pz
    (fun a b c _ H R => let D := -(12*(R-H)-exactK*(3*H))
      a≤b → b≤c → c=1 → D < ((1:ℝ)/2^40)*(1/25)^2 →
      |b-(1-a/2)|≤2*(5*(2:ℝ)^40+1)*D)
    (fun A B C hab hbc hc near => shoulder_near_optimal A B C hab hbc hc root near)

#print axioms integral_shoulder_near_optimal
end
end SharpIntervals
