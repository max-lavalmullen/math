import MathProofs.EqualMeansPairAdaptive.C0831
import MathProofs.OrderValueEqualMeansCertifiedCore

open scoped MeasureTheory
namespace OrderValue
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 900000

theorem equal_frontier_verified_cover : BernsteinCover frontierAnalytic frontierUnitBox frontierTensor := by
  have hu : pq0831.real=frontierUnitBox := by norm_num [pq0831,RationalBernsteinBox.real,frontierUnitBox]
  have hp : pp0831=arrayOfTensor (frontierTensor 0) := by decide +kernel
  have hq : pr0831=arrayOfTensor (frontierTensor 1) := by decide +kernel
  have H := pair_to_full (t := frontierTensor) pc0831
        (by rw [hp,tensorOfArray_roundtrip]) (by rw [hq,tensorOfArray_roundtrip])
  rwa [hu] at H

theorem equal_frontier_unit_lower {n m k : ℕ} (A : Law n) (B : Law m) (C : Law k)
    (a : mu A=1) (b : mu B=1) (c : mu C=1) :
    ((26+8*Real.sqrt 34)/75)*rF (stop A) (stop B) (stop C)≤hF (stop A) (stop B) (stop C) :=
  equal_frontier_unit_lower_from equal_frontier_verified_cover A B C a b c

theorem equal_frontier_integrable_lower
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : MeasureTheory.Measure Ω) (Q : MeasureTheory.Measure Ξ) (S : MeasureTheory.Measure Γ)
    [MeasureTheory.IsProbabilityMeasure P] [MeasureTheory.IsProbabilityMeasure Q]
    [MeasureTheory.IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : MeasureTheory.Integrable X P) (iy : MeasureTheory.Integrable Y Q)
    (iz : MeasureTheory.Integrable Z S)
    (px : ∀ᵐ x ∂P,0≤X x) (py : ∀ᵐ x ∂Q,0≤Y x) (pz : ∀ᵐ x ∂S,0≤Z x)
    (ab : integralStage Q Y 0=integralStage P X 0)
    (ac : integralStage S Z 0=integralStage P X 0) :
    ((26+8*Real.sqrt 34)/75)*rF (integralStage P X) (integralStage Q Y) (integralStage S Z)≤
      hF (integralStage P X) (integralStage Q Y) (integralStage S Z) :=
  equal_frontier_integrable_lower_from equal_frontier_verified_cover
    P Q S X Y Z hx hy hz ix iy iz px py pz ab ac

#print axioms equal_frontier_integrable_lower
#print axioms equal_frontier_verified_cover
#print axioms equal_frontier_unit_lower
end
end OrderValue
