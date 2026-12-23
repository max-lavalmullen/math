import MathProofs.SequentialFiniteValueLimit
import MathProofs.SequentialGaussianRiskContinuity

/-! Every finite optimal prior concentrates near the contact set of a
fixed compact limiting saddle, even though the scaled domain grows. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def outsideScaledNeighborhood (T : ℕ) (U : Set ℝ) : Set ℝ :=
  (fun x : ℝ ↦ x * Real.sqrt (T:ℝ)) ⁻¹' Uᶜ

theorem uniform_strict_gap_on_compact {A V : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hK₀ : K ⊆ Ici 0)
    (ν : ProbabilityMeasure (StrengthInterval A))
    (hs : ∀ a ∈ K, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V) :
    ∃ c > (0:ℝ), ∀ a ∈ K, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V-c := by
  rcases K.eq_empty_or_nonempty with rfl|hN
  · exact ⟨1,zero_lt_one,by simp⟩
  obtain ⟨a,ha,hmax⟩ := hK.exists_isMaxOn hN
    ((continuousOn_gaussianRisk_of_compact_prior ν).mono hK₀)
  refine ⟨V-gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)),sub_pos.mpr (hs a ha),?_⟩
  intro x hx
  have h := isMaxOn_iff.mp hmax x hx
  linarith only [h]

theorem eventually_fixedPrior_outside_gap {A ℓ L η V : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L)) (hV : 0 < V)
    {U : Set ℝ} (hU : IsOpen U)
    (hs : ∀ a ≥ 0, a ∉ U → gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V) :
    ∃ c > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      x ∈ outsideScaledNeighborhood T U →
        finiteRisk T x (finiteBayes (scaledFinitePrior T ν)) ≤ V-c := by
  obtain ⟨M,hM,H⟩ := fixedPrior_eventually_tail_lt ν hℓ hη (show 0 < V/2 by linarith) hm
  let K := Icc (0:ℝ) M ∩ Uᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right hU.isClosed_compl
  have hK₀ : K ⊆ Ici 0 := fun _ h ↦ h.1.1
  obtain ⟨c,hc,hG⟩ := uniform_strict_gap_on_compact hK hK₀ ν (fun a ha ↦ hs a ha.1.1 ha.2)
  let c' := min (c/2) (V/2)
  have hc' : 0 < c' := lt_min (by linarith) (by linarith)
  have hc1 : V-c < V-c' := by dsimp [c']; linarith [min_le_left (c/2) (V/2)]
  have hc2 : V/2 ≤ V-c' := by dsimp [c']; linarith [min_le_right (c/2) (V/2)]
  refine ⟨c',hc',?_⟩
  filter_upwards [H,eventually_finiteRisk_on_compact_lt hK hK₀ ν hG hc1,
    eventually_gt_atTop (0:ℕ)] with T htail hcompact hT x hx hxU
  have hz : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  let a := x * Real.sqrt (T:ℝ)
  have ha₀ : 0 ≤ a := mul_nonneg hx.1 hz.le
  have ha₁ : a ≤ Real.sqrt (T:ℝ) := by simpa [a] using mul_le_mul_of_nonneg_right hx.2 hz.le
  have he : localAccuracy T a = x := mul_div_cancel_right₀ _ hz.ne'
  rw [←he]
  by_cases h : a ≤ M
  · exact (hcompact a ⟨⟨ha₀,h⟩,hxU⟩).le
  · exact (htail a ⟨le_of_not_ge h,ha₁⟩).le.trans hc2

set_option maxHeartbeats 500000 in
theorem eventually_finiteOptimal_prior_concentration {A ℓ L η V : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    {U : Set ℝ} (hU : IsOpen U)
    (hs : ∀ a ≥ 0, a ∉ U → gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ μ, isFiniteOptimalPrior T μ →
      μ.real (outsideScaledNeighborhood T U) < ε := by
  obtain ⟨c,hc,H⟩ := eventually_fixedPrior_outside_gap ν hℓ hη hm hV hU hs
  let e := c*ε/3
  have he : 0 < e := by dsimp [e]; positivity
  have hTr := eventually_fixedPrior_trial_lt ν hℓ hη hm
    (show 0 < V+e by linarith) (show V < V+e by linarith) hG
  have hVlow := fixedCompactPrior_value_eventually_below_minimax ν
    (v := V-e) (by rw [hB]; linarith)
  filter_upwards [H,hTr,hVlow] with T hout hall hlow μ hμ
  letI := hμ.1.1
  let S := outsideScaledNeighborhood T U
  have hS : MeasurableSet S := hU.isClosed_compl.measurableSet.preimage
    (measurable_id.mul_const _)
  let r := fun x ↦ finiteRisk T x (finiteBayes (scaledFinitePrior T ν))
  have hir : Integrable r μ := by
    have HH := (continuousOn_finiteRisk T (finiteBayes (scaledFinitePrior T ν))).integrableOn_compact
      (μ := μ) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (strength_ae μ hμ.1)] at HH
  let f := S.indicator (fun _ : ℝ ↦ c)
  have hif : Integrable f μ := (integrable_const c).indicator hS
  have hI : ∫ x, r x ∂μ ≤ V+e-μ.real S*c := by
    have H' := integral_mono_ae hir ((integrable_const (V+e)).sub hif) (show
      ∀ᵐ x ∂μ, r x ≤ V+e-f x from by
        filter_upwards [strength_ae μ hμ.1] with x hx
        by_cases h : x ∈ S
        · rw [show f x = c from indicator_of_mem h _]
          linarith only [hout x hx h,he]
        · rw [show f x = 0 from indicator_of_notMem h _]
          linarith only [hall x hx])
    change (∫ x, r x ∂μ) ≤ ∫ x, (V+e)-f x ∂μ at H'
    rw [integral_sub (integrable_const _) hif] at H'
    simpa [f,integral_indicator_const c hS,smul_eq_mul] using H'
  have hr := finiteBayes_value_le_expected T μ hμ.1 (finiteBayes (scaledFinitePrior T ν))
  rw [hμ.2] at hr
  change finiteValue T ≤ ∫ x, r x ∂μ at hr
  have hp : μ.real S*c < c*ε := by
    dsimp [e] at *
    linarith only [hlow,hr,hI,mul_pos hc hε]
  exact (mul_lt_mul_right hc).mp (by simpa [mul_comm] using hp)

#print axioms eventually_fixedPrior_outside_gap
#print axioms eventually_finiteOptimal_prior_concentration
end
end MathProofs.SequentialRobustLearning
