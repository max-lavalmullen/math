import MathProofs.SequentialZeroTrial

/-! A positive limiting value rules out concentration at zero. Combined with
strict Gaussian contacts, all actual optimal finite priors have common
positive mass in a fixed band separated from zero. -/
open scoped Topology BigOperators
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem finiteRisk_le_one {T : ℕ} (hT : 0 < T) {x : ℝ} (hx : x ∈ Icc 0 1)
    {d : ℕ → ℕ → ℝ} (hd : CountForecastAdmissible d) : finiteRisk T x d ≤ 1 := by
  have hR : (0:ℝ) < T := by exact_mod_cast hT
  unfold finiteRisk
  apply (div_le_one hR).2
  calc
    _ ≤ ∑ t ∈ Finset.Icc 1 T, (1:ℝ) :=
      Finset.sum_le_sum (fun t _ ↦ (terminalCountRisk_bounded hx t (fun k _ ↦ hd t k)).2)
    _ = _ := by simp [Nat.card_Icc]

def finiteScaledBandSet (T : ℕ) (ℓ L : ℝ) : Set ℝ :=
  (fun x : ℝ ↦ x * Real.sqrt (T:ℝ)) ⁻¹' Icc ℓ L

theorem eventually_finiteOptimal_prior_positive_band {A ℓ₀ L₀ η V : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ₀ : 0 < ℓ₀) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ₀ L₀)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    {ℓ b L : ℝ} (hℓ : 0 < ℓ) (hlb : ℓ < b) (hbL : b < L)
    (hs : ∀ a ≥ 0, a ≠ 0 → a ≠ b →
      gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V) :
    ∀ᶠ T : ℕ in atTop, ∀ μ, isFiniteOptimalPrior T μ →
      V/8 ≤ μ.real (finiteScaledBandSet T ℓ L) := by
  obtain ⟨δ,hδ,H⟩ := eventually_zero_trial_small (show 0 < V/4 by linarith)
  let U := Iio δ ∪ Ioo ℓ L
  have hU : IsOpen U := isOpen_Iio.union isOpen_Ioo
  have hs' : ∀ a ≥ 0, a ∉ U → gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V := by
    intro a ha h
    apply hs a ha
    · rintro rfl
      exact h (Or.inl hδ)
    · rintro rfl
      exact h (Or.inr ⟨hlb,hbL⟩)
  have hc := eventually_finiteOptimal_prior_concentration ν hℓ₀ hη hm hV hB hG hU hs'
    (ε := V/8) (by linarith)
  have hv := fixedCompactPrior_value_eventually_below_minimax ν (v := V/2) (by rw [hB]; linarith)
  filter_upwards [H,hc,hv,eventually_gt_atTop (0:ℕ)] with T hzero hconc hval hT μ hμ
  letI := hμ.1.1
  let r := fun x ↦ finiteRisk T x (fun _ _ ↦ 0)
  let S := (fun x : ℝ ↦ x*Real.sqrt (T:ℝ)) ⁻¹' (Iio δ)ᶜ
  have hS : MeasurableSet S := isOpen_Iio.isClosed_compl.measurableSet.preimage (measurable_id.mul_const _)
  have hz : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  have hAd : CountForecastAdmissible (fun _ _ ↦ 0) := fun _ _ ↦ by norm_num
  have hir : Integrable r μ := by
    have HH := (continuousOn_finiteRisk T (fun _ _ ↦ 0)).integrableOn_compact (μ := μ) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (strength_ae μ hμ.1)] at HH
  let f := S.indicator (fun _ : ℝ ↦ (1:ℝ))
  have hif : Integrable f μ := (integrable_const 1).indicator hS
  have hI : ∫ x, r x ∂μ ≤ V/4+μ.real S := by
    have H' := integral_mono_ae hir ((integrable_const (V/4)).add hif) (show
      ∀ᵐ x ∂μ, r x ≤ V/4+f x from by
        filter_upwards [strength_ae μ hμ.1] with x hx
        by_cases h : x ∈ S
        · rw [show f x = 1 from indicator_of_mem h _]
          linarith only [finiteRisk_le_one hT hx hAd,hV]
        · rw [show f x = 0 from indicator_of_notMem h _]
          have hA : x*Real.sqrt (T:ℝ) < δ := not_not.mp h
          have he : localAccuracy T (x*Real.sqrt (T:ℝ)) = x := mul_div_cancel_right₀ _ hz.ne'
          have hh := hzero _ ⟨mul_nonneg hx.1 hz.le,hA.le⟩
          rw [he] at hh
          change r x < V/4 at hh
          linarith only [hh])
    change (∫ x, r x ∂μ) ≤ ∫ x, V/4+f x ∂μ at H'
    rw [integral_add (integrable_const _) hif] at H'
    simpa [f,integral_indicator_const (1:ℝ) hS,smul_eq_mul] using H'
  have hr := finiteBayes_value_le_expected T μ hμ.1 (fun _ _ ↦ 0)
  rw [hμ.2] at hr
  change finiteValue T ≤ ∫ x, r x ∂μ at hr
  have hmass : V/4 < μ.real S := by linarith only [hval,hr,hI]
  have hsub : S ⊆ outsideScaledNeighborhood T U ∪ finiteScaledBandSet T ℓ L := by
    intro x hx
    by_cases h : x ∈ outsideScaledNeighborhood T U
    · exact Or.inl h
    · have hu : x*Real.sqrt (T:ℝ) ∈ U := not_not.mp h
      rcases hu with h₁|h₂
      · exact (hx h₁).elim
      · exact Or.inr ⟨h₂.1.le,h₂.2.le⟩
  have hh : μ.real S ≤ μ.real (outsideScaledNeighborhood T U) + μ.real (finiteScaledBandSet T ℓ L) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith only [hmass,hh,hconc μ hμ]

#print axioms eventually_finiteOptimal_prior_positive_band
end
end MathProofs.SequentialRobustLearning
