import MathProofs.OrderValueRareExactStageTransfer

namespace OrderValue
open MeasureTheory
noncomputable section

lemma hF_swap12 (F G Z : ℝ → ℝ) : hF F G Z=hF G F Z := by
  have A : avgF F G=avgF G F := by unfold avgF; rw [add_comm]
  have B : avgF F Z=avgF Z F := by unfold avgF; rw [add_comm]
  have C : avgF G Z=avgF Z G := by unfold avgF; rw [add_comm]
  unfold hF
  rw [A,B,C]
  ring

lemma hF_swap23 (F G Z : ℝ → ℝ) : hF F G Z=hF F Z G := by
  have A : avgF F G=avgF G F := by unfold avgF; rw [add_comm]
  have B : avgF F Z=avgF Z F := by unfold avgF; rw [add_comm]
  have C : avgF G Z=avgF Z G := by unfold avgF; rw [add_comm]
  unfold hF
  rw [A,B,C]
  ring

lemma rF_swap12 (F G Z : ℝ → ℝ) : rF F G Z=rF G F Z := by
  unfold rF
  ring

lemma rF_swap23 (F G Z : ℝ → ℝ) : rF F G Z=rF F Z G := by
  unfold rF
  ring

/-- The full pair of online values of any integrable independent
triple is attained by a finite triple with the same three means.
This preserves equality, not only threshold inequalities. -/
theorem integral_three_exact_finite_values
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : Ω → ℝ) (Y : Ξ → ℝ) (Z : Γ → ℝ)
    (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (ix : Integrable X P) (iy : Integrable Y Q) (iz : Integrable Z S)
    (px : ∀ x, 0≤X x) (py : ∀ y, 0≤Y y) (pz : ∀ z, 0≤Z z) :
    ∃ n m k : ℕ, ∃ A : Law n, ∃ B : Law m, ∃ C : Law k,
      mu A=integralStage P X 0 ∧ mu B=integralStage Q Y 0 ∧ mu C=integralStage S Z 0 ∧
      hF (stop A) (stop B) (stop C)=
        hF (integralStage P X) (integralStage Q Y) (integralStage S Z) ∧
      rF (stop A) (stop B) (stop C)=
        rF (integralStage P X) (integralStage Q Y) (integralStage S Z) := by
  let F := integralStage P X
  let G := integralStage Q Y
  let J := integralStage S Z
  obtain ⟨n,A,am,_,_,_,h1,r1⟩ := integral_middle_exact_stage P X hx ix px G J 0 0
  obtain ⟨m,B,bm,_,_,_,h2,r2⟩ := integral_middle_exact_stage Q Y hy iy py (stop A) J 0 0
  obtain ⟨k,C,cm,_,_,_,h3,r3⟩ := integral_middle_exact_stage S Z hz iz pz (stop A) (stop B) 0 0
  refine ⟨n,m,k,A,B,C,?_,?_,?_,?_,?_⟩
  · rwa [stop_zero_eq] at am
  · rwa [stop_zero_eq] at bm
  · rwa [stop_zero_eq] at cm
  · change _ = hF F G J
    calc
      _ = hF (stop A) (stop C) (stop B) := hF_swap23 _ _ _
      _ = hF (stop A) J (stop B) := h3
      _ = hF (stop A) (stop B) J := hF_swap23 _ _ _
      _ = hF (stop A) G J := h2
      _ = hF G (stop A) J := hF_swap12 _ _ _
      _ = hF G F J := h1
      _ = _ := hF_swap12 _ _ _
  · change _ = rF F G J
    calc
      _ = rF (stop A) (stop C) (stop B) := rF_swap23 _ _ _
      _ = rF (stop A) J (stop B) := r3
      _ = rF (stop A) (stop B) J := rF_swap23 _ _ _
      _ = rF (stop A) G J := r2
      _ = rF G (stop A) J := rF_swap12 _ _ _
      _ = rF G F J := r1
      _ = _ := rF_swap12 _ _ _

#print axioms integral_three_exact_finite_values
end
end OrderValue
