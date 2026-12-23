import MathProofs.SequentialCompactTrial
import MathProofs.SequentialFixedBand

/-! Actual finite minimax convergence follows from a compact Gaussian saddle
with a positive-strength band. This implication does not assume any limiting
behavior of the actual finite optimal priors. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem finiteValue_le_worst (T : ℕ) (hT : 0 < T) (d : ℕ → ℕ → ℝ) :
    finiteValue T ≤ worstCountRisk T d := by
  obtain ⟨μ,_,hμ,_,hV,_⟩ := finite_minimax_attained_unique T hT
  rw [←hV]
  exact (finiteBayes_value_le_expected T μ hμ d).trans (finite_expected_le_worst T μ hμ d)

theorem eventually_fixedPrior_trial_lt {A ℓ L η V u : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L))
    (hu₀ : 0 < u) (hu : V < u)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V) :
    ∀ᶠ T : ℕ in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      finiteRisk T x (finiteBayes (scaledFinitePrior T ν)) < u := by
  obtain ⟨M,hM,H⟩ := fixedPrior_eventually_tail_lt ν hℓ hη hu₀ hm
  filter_upwards [H,eventually_finiteRisk_compact_trial_lt ν
    (M := M) (fun a ha ↦ hG a ha.1) hu,eventually_gt_atTop (0:ℕ)] with T htail hcompact hT x hx
  have hs : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  let a := x * Real.sqrt (T:ℝ)
  have ha₀ : 0 ≤ a := mul_nonneg hx.1 hs.le
  have ha₁ : a ≤ Real.sqrt (T:ℝ) := by
    simpa [a] using mul_le_mul_of_nonneg_right hx.2 hs.le
  have he : localAccuracy T a = x := mul_div_cancel_right₀ _ hs.ne'
  rw [←he]
  by_cases h : a ≤ M
  · exact hcompact a ⟨ha₀,h⟩
  · exact htail a ⟨(le_of_not_ge h),ha₁⟩

theorem finiteValue_tendsto_of_compact_gaussian_saddle {A ℓ L η V : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V) :
    Tendsto finiteValue atTop (𝓝 V) := by
  apply tendsto_order.mpr
  constructor
  · intro v hv
    exact fixedCompactPrior_value_eventually_below_minimax ν (hB ▸ hv)
  · intro u hu
    let u' := (u+V)/2
    have hu' : V < u' := by dsimp [u']; linarith
    have h' : u' < u := by dsimp [u']; linarith
    filter_upwards [eventually_fixedPrior_trial_lt ν hℓ hη hm (hV.trans hu') hu' hG,
      eventually_gt_atTop (0:ℕ)] with T hTr hT
    let d := finiteBayes (scaledFinitePrior T ν)
    refine ((finiteValue_le_worst T hT d).trans ?_).trans_lt h'
    apply csSup_le
    · exact ⟨finiteRisk T 0 d,0,by norm_num,rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (hTr x hx).le

#print axioms finiteValue_tendsto_of_compact_gaussian_saddle
end
end MathProofs.SequentialRobustLearning
