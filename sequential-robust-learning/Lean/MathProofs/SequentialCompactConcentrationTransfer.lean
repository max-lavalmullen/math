import MathProofs.SequentialFixedOptimalPriorFamily

/-! Exact transfer of localization from the physical prior into the scaled
compact interval used for weak convergence. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem compactPrior_scaled_concentration_eq {A : ℝ} {T : ℕ} (hT : 0 < T)
    (q : ProbabilityMeasure (StrengthInterval A)) {U : Set ℝ} (hU : MeasurableSet U) :
    (scaledFinitePrior T q).real (outsideScaledNeighborhood T U) =
      (q : Measure (StrengthInterval A)).real (Subtype.val ⁻¹' Uᶜ) := by
  have hs : Real.sqrt (T:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hT)).ne'
  have hm : Measurable (fun x : StrengthInterval A ↦ localAccuracy T (x:ℝ)) :=
    measurable_subtype_coe.div_const _
  rw [Measure.real,Measure.real,scaledFinitePrior,Measure.map_apply hm]
  · congr 2
    ext x
    change localAccuracy T (x:ℝ) * Real.sqrt (T:ℝ) ∈ Uᶜ ↔ (x:ℝ) ∈ Uᶜ
    rw [localAccuracy,div_mul_cancel₀ _ hs]
  · exact (measurable_id.mul_const _ hU.compl)

theorem eventual_compactOptimal_contact_concentration {A M ℓ L η V b : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    (hs : ∀ a ≥ 0, a ≠ 0 → a ≠ b →
      gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V)
    (hb : b ∈ Icc 0 M) (hM : 0 ≤ M)
    {U : Set (StrengthInterval M)} (hU : IsOpen U)
    (hU₀ : ⟨0,le_rfl,hM⟩ ∈ U) (hU₁ : ⟨b,hb⟩ ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ q : ProbabilityMeasure (StrengthInterval M),
      isFiniteOptimalPrior T (scaledFinitePrior T q) → (q : Measure _).real Uᶜ < ε := by
  obtain ⟨U',hU',rfl⟩ : ∃ V' : Set ℝ, IsOpen V' ∧ Subtype.val ⁻¹' V' = U :=
    isOpen_induced_iff.mp hU
  have H := eventually_finiteOptimal_prior_concentration ν hℓ hη hm hV hB hG hU'
    (fun a ha hna ↦ hs a ha (fun he ↦ hna (he ▸ hU₀)) (fun he ↦ hna (he ▸ hU₁))) hε
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with T hT hT₀ q hq
  rw [← Set.preimage_compl,← compactPrior_scaled_concentration_eq hT₀ q hU'.measurableSet]
  exact hT _ hq

#print axioms compactPrior_scaled_concentration_eq
#print axioms eventual_compactOptimal_contact_concentration
end
end MathProofs.SequentialRobustLearning
