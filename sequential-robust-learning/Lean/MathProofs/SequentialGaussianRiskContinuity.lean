import MathProofs.SequentialCompactTrial

/-! A diagonal argument gives continuity of the Gaussian strength profile
directly from the moving-strength limit of the actual finite experiment. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

theorem continuousOn_gaussianRisk_of_compact_prior {A : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) :
    ContinuousOn (fun a ↦ gaussianRisk a (gaussianBayes (scaledGaussianPrior ν))) (Ici 0) := by
  let g (a : ℝ) := gaussianRisk a (gaussianBayes (scaledGaussianPrior ν))
  let r (T : ℕ) (a : ℝ) := finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T ν))
  change ContinuousOn g (Ici 0)
  rw [continuousOn_iff_continuous_restrict, continuous_iff_seqContinuous]
  intro x a hx
  have hL (a : Ici (0:ℝ)) : Tendsto (fun n ↦ r n a) atTop (𝓝 (g a)) :=
    finiteRisk_compactPrior_gaussianRisk_limit tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ a.2)
  have hE (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, dist (r n (x k)) (g (x k)) < 1 / ((k:ℝ)+1) := by
    exact eventually_atTop.mp (Metric.tendsto_nhds.mp (hL (x k)) _ (by positivity))
  choose N hN using hE
  let i : ℕ → ℕ := Nat.rec (N 0) (fun k y ↦ max (y+1) (N (k+1)))
  have hi₀ : ∀ n, N n ≤ i n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hi : StrictMono i := strictMono_nat_of_lt_succ fun n ↦
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hx' : Tendsto (fun n ↦ (x n : ℝ)) atTop (𝓝 (a:ℝ)) :=
    (continuous_subtype_val.tendsto a).comp hx
  obtain ⟨y,hy,he,hout⟩ := exists_tendsto_extension hi hx'
  have hy₀ : ∀ᶠ n in atTop, 0 ≤ y n := Eventually.of_forall fun n ↦ by
    rcases em (n ∈ range i) with ⟨k,rfl⟩|hn
    · rw [he]; exact (x k).2
    · rw [hout n hn]; exact a.2
  have h := (finiteRisk_compactPrior_gaussianRisk_limit (ν := ν)
    tendsto_const_nhds hy hy₀).comp hi.tendsto_atTop
  have hr : Tendsto (fun k ↦ r (i k) (x k)) atTop (𝓝 (g a)) := by
    refine h.congr (fun k ↦ ?_)
    change r (i k) (y (i k)) = r (i k) (x k)
    rw [he]
  have hdist : Tendsto (fun k ↦ dist (r (i k) (x k)) (g (x k))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hN k _ (hi₀ k)).le)
    have H0 : Tendsto (fun k : ℕ ↦ (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have H := H0.inv_tendsto_atTop
    simpa [one_div] using H
  exact tendsto_of_tendsto_of_dist hr hdist
#print axioms continuousOn_gaussianRisk_of_compact_prior
end
end MathProofs.SequentialRobustLearning
