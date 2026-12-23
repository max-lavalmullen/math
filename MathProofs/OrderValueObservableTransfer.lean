import MathProofs.OrderValueCrossCapTransfer

namespace OrderValue
open MeasureTheory
noncomputable section

/-- Any inequality in the two payoffs, three means, and six cross-caps
    transfers unchanged from four-point laws to arbitrary integrable laws. -/
theorem integral_observable_transfer
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ᵐ x ∂P, 0≤X x) (py : ∀ᵐ y ∂Q, 0≤Y y) (pz : ∀ᵐ z ∂S, 0≤Z z)
    (data : ℝ → ℝ → ℝ → (Fin 6 → ℝ) → ℝ → ℝ → Prop)
    (finite : ∀ (A B C : Law 4), data (mu A) (mu B) (mu C)
      (crossCaps (stop A) (stop B) (stop C)) (H3 A B C) (R3 A B C)) :
    let F := integralStage P X
    let G := integralStage Q Y
    let J := integralStage S Z
    data (F 0) (G 0) (J 0) (crossCaps F G J) (hF F G J) (rF F G J) := by
  obtain ⟨A,B,C,am,bm,cm,E,H,R⟩ :=
    integral_three_exact_four_point_all_cross_caps_ae P Q S X Y Z hx hy hz ix iy iz px py pz
  have g := finite A B C
  rw [hF_stop,hiddenThree_value] at H
  rw [rF_stop,revealedThree_value] at R
  rw [am,bm,cm,E,H,R] at g
  exact g

#print axioms integral_observable_transfer
end
end OrderValue
