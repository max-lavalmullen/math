import MathProofs.EqualMeansIntegrable.IntegrableJoint
namespace OrderValue
open MeasureTheory Filter Topology
noncomputable section

/-- All extremizer conclusions, now on arbitrary probability spaces with
measurable, nonnegative, unit-mean integrable offers. -/
theorem equal_integrable_extremizer_classification
    {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Ξ) (S : Measure Γ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure S]
    (X : ℕ → Ω → ℝ) (Y : ℕ → Ξ → ℝ) (Z : ℕ → Γ → ℝ)
    (hx : ∀ i, Measurable (X i)) (hy : ∀ i, Measurable (Y i)) (hz : ∀ i, Measurable (Z i))
    (ix : ∀ i, Integrable (X i) P) (iy : ∀ i, Integrable (Y i) Q) (iz : ∀ i, Integrable (Z i) S)
    (px : ∀ i ω, 0≤X i ω) (py : ∀ i ω, 0≤Y i ω) (pz : ∀ i ω, 0≤Z i ω)
    (mx : ∀ i, ∫ ω,X i ω ∂P=1) (my : ∀ i, ∫ ω,Y i ω ∂Q=1)
    (mz : ∀ i, ∫ ω,Z i ω ∂S=1)
    (xy : ∀ i, integralStage P (X i) 1 ≤ integralStage Q (Y i) 1)
    (yz : ∀ i, integralStage Q (Y i) 1 ≤ integralStage S (Z i) 1)
    (lim : Tendsto (fun i => hF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))/
      rF (integralStage P (X i)) (integralStage Q (Y i)) (integralStage S (Z i))) atTop
      (𝓝 ((26+8*Real.sqrt 34)/75))) :
    Tendsto (fun i => ∫ ω,|X i ω-1| ∂P) atTop (𝓝 0) ∧
    (∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) →
      Tendsto (fun i => ∫ ω,f (Y i ω) ∂Q) atTop
      (𝓝 (equalFrontierC/(2+equalFrontierC)*f 0+(1-equalFrontierC/(2+equalFrontierC))*f (1+equalFrontierC/2)))) ∧
    (∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) → (∀ s, |f s|≤1) →
      Tendsto (fun i => ∫ ω,f (Z i ω) ∂S) atTop
        (𝓝 (equalFrontierC*f 0+(1-equalFrontierC)*f upperShoulder))) ∧
    (∀ R≥2, Tendsto (fun i => intTailMean S (Z i) R) atTop (𝓝 ((19-2*Real.sqrt 34)/10))) ∧
    Tendsto (fun i => intTailProb S (Z i) (integralStage Q (Y i) 1)) atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0<δ → ∃ K : ℝ, ∀ i, intTailMean P (X i) K≤δ) ∧
    (∀ δ : ℝ, 0<δ → ∃ K : ℝ, ∀ i, intTailMean Q (Y i) K≤δ) ∧
    ¬ (∀ δ : ℝ, 0<δ → ∃ K : ℝ, ∀ i, intTailMean S (Z i) K≤δ) ∧
    (∀ f : ℝ → ℝ → ℝ → ℝ,
      (∀ s t y z, |f s y z-f t y z|≤|s-t|) →
      (∀ x s t z, |f x s z-f x t z|≤|s-t|) →
      (∀ x y s t, |f x y s-f x y t|≤|s-t|) →
      (∀ x y z, |f x y z|≤1) →
      Tendsto (fun i => ∫ x, (∫ y, (∫ z, f (X i x) (Y i y) (Z i z) ∂S) ∂Q) ∂P)
        atTop (𝓝 (equalLimitJoint f))) := by
  obtain ⟨first,middle,high⟩ := equal_integrable_extremizers_bulk_middle P Q S X Y Z hx hy hz ix iy iz px py pz mx my mz xy yz lim
  have high' : ∀ f : ℝ → ℝ, (∀ s t, |f s-f t|≤|s-t|) → (∀ s, |f s|≤1) →
      Tendsto (fun i => ∫ ω,f (Z i ω) ∂S) atTop
        (𝓝 (equalFrontierC*f 0+(1-equalFrontierC)*f upperShoulder)) := high
  have tail : ∀ R≥2, Tendsto (fun i => intTailMean S (Z i) R) atTop
      (𝓝 ((19-2*Real.sqrt 34)/10)) :=
    fun R hR => high_bulk_fixed_tail_escape S Z hz iz pz mz high' hR
  exact ⟨first,middle,high',tail,
    high_bulk_moving_tail_prob Q S Y Z hz iz middle high',
    first_uniform_tail P X hx ix px first,
    middle_uniform_tail Q Y hy iy py middle,
    high_not_uniform_tail S Z hz iz pz tail,
    equal_integrable_extremizers_joint P Q S X Y Z hx hy hz ix iy iz px py pz mx my mz xy yz lim⟩

#print axioms unit_law_approx_exact_stage
#print axioms unit_stage_approx_ratio
#print axioms equal_integrable_extremizers_bulk_middle
#print axioms high_bulk_fixed_tail_escape
#print axioms high_bulk_moving_tail_prob
#print axioms first_uniform_tail
#print axioms middle_uniform_tail
#print axioms high_not_uniform_tail
#print axioms equal_integrable_extremizers_joint
#print axioms equal_integrable_extremizer_classification
end
end OrderValue
