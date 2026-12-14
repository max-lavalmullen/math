import MathProofs.SequentialGaussianRiskContinuity

/-! Uniform convergence of actual finite risk profiles on compact strength
ranges, also for any weakly convergent sequence of compact training priors. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem eventually_finiteRisk_uniform_on_compact {A : ℝ}
    {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {K : Set ℝ} (hK : IsCompact K) (hK₀ : K ⊆ Ici 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ a ∈ K,
      |finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T (μ T))) -
        gaussianRisk a (gaussianBayes (scaledGaussianPrior ν))| < ε := by
  by_contra h
  obtain ⟨i,hi,hi'⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push_neg at hi'
  choose x hx hbad using hi'
  obtain ⟨a,ha,j,hj,hxj⟩ := hK.tendsto_subseq hx
  have hij : StrictMono (i ∘ j) := hi.comp hj
  obtain ⟨y,hy,he,hout⟩ := exists_tendsto_extension hij hxj
  have hy₀ : ∀ᶠ T : ℕ in atTop, 0 ≤ y T := Eventually.of_forall fun T ↦ by
    rcases em (T ∈ Set.range (i ∘ j)) with ⟨n,rfl⟩|H
    · rw [he]; exact hK₀ (hx (j n))
    · rw [hout T H]; exact hK₀ ha
  have H := (finiteRisk_compactPrior_gaussianRisk_limit hμ hy hy₀).comp (hij.tendsto_atTop)
  have hC := ((continuousOn_gaussianRisk_of_compact_prior ν) a (hK₀ ha)).tendsto
  have hN : Tendsto (x ∘ j) atTop (𝓝[Ici 0] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxj,Eventually.of_forall (fun n ↦ hK₀ (hx (j n)))⟩
  have hD := (H.sub (hC.comp hN)).abs
  rw [sub_self,abs_zero] at hD
  have H' := hD.eventually (p := fun r ↦ r < ε) (gt_mem_nhds hε)
  obtain ⟨n,hn⟩ := H'.exists
  change |finiteRisk (i (j n)) (localAccuracy (i (j n)) (y ((i ∘ j) n)))
      (finiteBayes (scaledFinitePrior (i (j n)) (μ (i (j n))))) -
      gaussianRisk (x (j n)) (gaussianBayes (scaledGaussianPrior ν))| < ε at hn
  rw [he n] at hn
  exact (not_lt_of_ge (hbad (j n))) hn

#print axioms eventually_finiteRisk_uniform_on_compact
end
end MathProofs.SequentialRobustLearning
