import MathProofs.SequentialFinitePriorConcentration

/-! The degenerate prior at zero gives a trial rule whose risk is uniformly
small in a whole neighborhood of zero for long finite experiments. -/
open scoped Topology
open MeasureTheory Set Filter
namespace MathProofs.SequentialRobustLearning
noncomputable section

def zeroCompactPrior : ProbabilityMeasure (StrengthInterval 0) :=
  ⟨Measure.dirac ⟨0,le_rfl,le_rfl⟩,Measure.dirac.isProbabilityMeasure⟩

theorem scaledFinitePrior_zeroCompact (T : ℕ) :
    scaledFinitePrior T zeroCompactPrior = Measure.dirac 0 := by
  rw [scaledFinitePrior]
  change Measure.map _ (Measure.dirac _) = _
  rw [Measure.map_dirac (show Measurable (fun a : StrengthInterval 0 ↦ localAccuracy T a) from measurable_subtype_coe.div_const _)]
  simp [localAccuracy]

theorem scaledGaussianPrior_zeroCompact :
    scaledGaussianPrior zeroCompactPrior = Measure.dirac 0 := by
  rw [scaledGaussianPrior]
  change Measure.map _ (Measure.dirac _) = _
  rw [Measure.map_dirac measurable_subtype_coe]

theorem finiteBayes_zeroPrior (t k : ℕ) : finiteBayes (Measure.dirac 0) t k = 0 := by
  have H : countOracle 0 t k = 0 := by simp [countOracle,countLikelihood]
  simp [finiteBayes,H]

theorem gaussianBayes_zeroPrior (s z : ℝ) : gaussianBayes (Measure.dirac 0) s z = 0 := by
  simp [gaussianBayes,gaussianOracle]

theorem eventually_zero_trial_small {v : ℝ} (hv : 0 < v) :
    ∃ δ > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ a ∈ Icc (0:ℝ) δ,
      finiteRisk T (localAccuracy T a) (fun _ _ ↦ 0) < v := by
  let g := fun a ↦ gaussianRisk a (gaussianBayes (scaledGaussianPrior zeroCompactPrior))
  have hG : ContinuousWithinAt g (Ici 0) (0:ℝ) :=
    continuousOn_gaussianRisk_of_compact_prior zeroCompactPrior (0:ℝ) (by norm_num)
  have h0 : g 0 = 0 := by simp [g,scaledGaussianPrior_zeroCompact,gaussianBayes_zeroPrior,gaussianRisk,gaussianOracle]
  have H := hG.eventually (p := fun r ↦ r < v/2) (gt_mem_nhds (by rw [h0]; linarith))
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhdsWithin_iff.mp H
  let δ := d/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h (a : ℝ) (ha : a ∈ Icc (0:ℝ) δ) : g a ≤ v/2 := by
    have hb : a ∈ Metric.ball 0 d := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
      exact ha.2.trans_lt (by dsimp [δ]; linarith)
    exact (hD ⟨hb,ha.1⟩).le
  refine ⟨δ,hδ,?_⟩
  have hF := eventually_finiteRisk_compact_trial_lt zeroCompactPrior h (show v/2 < v by linarith)
  filter_upwards [hF] with T hT a ha
  have hh := hT a ha
  rw [scaledFinitePrior_zeroCompact,show finiteBayes (Measure.dirac 0) = (fun _ _ ↦ 0) from
    funext fun t ↦ funext fun k ↦ finiteBayes_zeroPrior t k] at hh
  exact hh

#print axioms eventually_zero_trial_small
end
end MathProofs.SequentialRobustLearning
