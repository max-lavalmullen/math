import MathProofs.SequentialTwoContactWeakLimit

/-! Two moments identify and recover the moving interior location and weight. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem twoAtom_parameters_tendsto_of_two_moments {I : Type*} {F : Filter I} {a v : I → ℝ}
    {b w : ℝ} (hb : 0 < b) (hw : 0 < w)
    (h₁ : Tendsto (fun i ↦ v i * a i) F (𝓝 (w*b)))
    (h₂ : Tendsto (fun i ↦ v i * (a i)^2) F (𝓝 (w*b^2))) :
    Tendsto a F (𝓝 b) ∧ Tendsto v F (𝓝 w) := by
  have hN : w*b ≠ 0 := (mul_pos hw hb).ne'
  have he : w*b^2/(w*b) = b := by field_simp; ring
  have H := h₂.div h₁ hN
  rw [he] at H
  have hA : Tendsto a F (𝓝 b) := by
    refine H.congr' ?_
    filter_upwards [h₁.eventually (isOpen_ne.mem_nhds hN)] with i hi
    exact (div_eq_iff hi).mpr (by ring)
  have hW : Tendsto v F (𝓝 w) := by
    have H' := h₁.div hA hb.ne'
    rw [mul_div_cancel_right₀ _ hb.ne'] at H'
    refine H'.congr' ?_
    filter_upwards [hA.eventually (isOpen_ne.mem_nhds hb.ne')] with i hi
    exact mul_div_cancel_right₀ _ hi
  exact ⟨hA,hW⟩

theorem compact_prior_moment_via_scaledFinite {M : ℝ} {T : ℕ} (hT : 0 < T)
    (q : ProbabilityMeasure (StrengthInterval M)) (k : ℕ) :
    (∫ x : StrengthInterval M, (x:ℝ)^k ∂(q : Measure _)) =
      ∫ a, (a*Real.sqrt (T:ℝ))^k ∂scaledFinitePrior T q := by
  have hφ : Measurable (fun x : StrengthInterval M ↦ localAccuracy T (x:ℝ)) :=
    measurable_subtype_coe.div_const _
  have hF : Continuous (fun a : ℝ ↦ (a*Real.sqrt (T:ℝ))^k) :=
    (continuous_id.mul continuous_const).pow _
  unfold scaledFinitePrior
  rw [integral_map hφ.aemeasurable hF.aestronglyMeasurable]
  congr 1
  funext x
  rw [localAccuracy,div_mul_cancel₀ _ ((Real.sqrt_pos.2 (by exact_mod_cast hT)).ne')]

theorem compact_prior_moment_via_scaledGaussian {M : ℝ}
    (q : ProbabilityMeasure (StrengthInterval M)) (k : ℕ) :
    (∫ x : StrengthInterval M, (x:ℝ)^k ∂(q : Measure _)) =
      ∫ a : ℝ, a^k ∂scaledGaussianPrior q := by
  unfold scaledGaussianPrior
  rw [integral_map measurable_subtype_coe.aemeasurable ((show Continuous (fun a : ℝ ↦ a^k) from continuous_id.pow k).aestronglyMeasurable)]

theorem finite_twoAtom_parameters_of_weak_limit {M : ℝ}
    {q : ℕ → ProbabilityMeasure (StrengthInterval M)}
    {q₀ : ProbabilityMeasure (StrengthInterval M)} (hQ : Tendsto q atTop (𝓝 q₀))
    {a v : ℕ → ℝ} {b w : ℝ} (hb : 0 < b) (hw : w ∈ Ioo 0 1)
    (hT : ∀ᶠ T : ℕ in atTop, v T ∈ Icc 0 1 ∧
      scaledFinitePrior T (q T) = twoPointPrior (localAccuracy T (a T)) (v T))
    (h₀ : scaledGaussianPrior q₀ = twoPointPrior b w) :
    Tendsto a atTop (𝓝 b) ∧ Tendsto v atTop (𝓝 w) := by
  letI : CompactSpace (StrengthInterval M) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hMom (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun i ↦ v i * (a i)^k) atTop (𝓝 (w*b^k)) := by
    let f : BoundedContinuousFunction (StrengthInterval M) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ (x:ℝ)^k,continuous_subtype_val.pow _⟩
    have H := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) f
    change Tendsto (fun i ↦ ∫ x : StrengthInterval M, (x:ℝ)^k ∂(q i : Measure _)) atTop
      (𝓝 (∫ x : StrengthInterval M, (x:ℝ)^k ∂(q₀ : Measure _))) at H
    rw [compact_prior_moment_via_scaledGaussian,h₀,integral_twoPointPrior _ _ hw.1.le hw.2.le,
      zero_pow hk,mul_zero,zero_add] at H
    refine H.congr' ?_
    filter_upwards [hT,eventually_gt_atTop (0:ℕ)] with i hi hPos
    rw [compact_prior_moment_via_scaledFinite hPos,hi.2,integral_twoPointPrior _ _ hi.1.1 hi.1.2,
      zero_mul,zero_pow hk,mul_zero,zero_add,localAccuracy,
      div_mul_cancel₀ _ ((Real.sqrt_pos.2 (by exact_mod_cast hPos)).ne')]
  exact twoAtom_parameters_tendsto_of_two_moments hb hw.1 (by simpa using hMom 1 (by decide))
    (hMom 2 (by decide))

#print axioms twoAtom_parameters_tendsto_of_two_moments
#print axioms finite_twoAtom_parameters_of_weak_limit
end
end MathProofs.SequentialRobustLearning
