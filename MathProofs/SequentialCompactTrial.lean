import MathProofs.SequentialFixedPriorValue

/-! Moving-strength upper bounds are uniform on compact trial ranges. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

/-- Extend a convergent sequence on a subschedule, filling the gaps with its
limit. The resulting sequence converges on the full natural numbers. -/
theorem exists_tendsto_extension {X : Type*} [TopologicalSpace X]
    {i : ℕ → ℕ} (hi : StrictMono i) {x : ℕ → X} {a : X}
    (hx : Tendsto x atTop (𝓝 a)) :
    ∃ y : ℕ → X, Tendsto y atTop (𝓝 a) ∧ (∀ n, y (i n) = x n) ∧
      ∀ n ∉ Set.range i, y n = a := by
  classical
  let y (n : ℕ) := if n ∈ Set.range i then x (Function.invFun i n) else a
  have hy (n : ℕ) : y (i n) = x n := by
    simp [y,Function.leftInverse_invFun hi.injective n]
  refine ⟨y,?_,hy,fun n hn ↦ if_neg hn⟩
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.eventually hU)
  filter_upwards [eventually_ge_atTop (i N)] with n hn
  rcases em (n ∈ Set.range i) with ⟨m,rfl⟩|h
  · change y (i m) ∈ U
    rw [hy]
    exact hN m ((hi.le_iff_le).mp hn)
  · have ha := mem_of_mem_nhds hU
    change y n ∈ U
    rw [show y n = a from if_neg h]
    exact ha

/-- A common bound on the limiting risk bounds all finite risks on the trial
range, up to arbitrary positive slack; no uniform CLT is assumed. -/
theorem eventually_finiteRisk_on_compact_lt {A V : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hK₀ : K ⊆ Set.Ici 0)
    (ν : ProbabilityMeasure (StrengthInterval A))
    (hG : ∀ a ∈ K, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    {u : ℝ} (hu : V < u) :
    ∀ᶠ T : ℕ in atTop, ∀ a ∈ K,
      finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T ν)) < u := by
  by_contra h
  obtain ⟨i,hi,hi'⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  push_neg at hi'
  choose x hx hbad using hi'
  obtain ⟨a,ha,j,hj,hxj⟩ := hK.tendsto_subseq (fun n ↦ hx n)
  have hij : StrictMono (i ∘ j) := hi.comp hj
  obtain ⟨y,hy,he,hout⟩ := exists_tendsto_extension hij hxj
  have hy₀ : ∀ᶠ T : ℕ in atTop, 0 ≤ y T := Eventually.of_forall fun T ↦ by
    rcases em (T ∈ Set.range (i ∘ j)) with ⟨n,rfl⟩|H
    · rw [he]; exact hK₀ (hx (j n))
    · rw [hout T H]; exact hK₀ ha
  have H := (finiteRisk_compactPrior_gaussianRisk_limit (ν := ν)
    tendsto_const_nhds hy hy₀).comp (hij.tendsto_atTop)
  have HH := H.eventually (p := fun r ↦ r < u) (gt_mem_nhds ((hG a ha).trans_lt hu))
  obtain ⟨n,hn⟩ := HH.exists
  change finiteRisk (i (j n)) (localAccuracy (i (j n)) (y ((i ∘ j) n)))
      (finiteBayes (scaledFinitePrior (i (j n)) ν)) < u at hn
  rw [he n] at hn
  exact (not_lt_of_ge (hbad (j n))) hn

theorem eventually_finiteRisk_compact_trial_lt {A M V : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A))
    (hG : ∀ a ∈ Set.Icc 0 M, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    {u : ℝ} (hu : V < u) :
    ∀ᶠ T : ℕ in atTop, ∀ a ∈ Set.Icc 0 M,
      finiteRisk T (localAccuracy T a) (finiteBayes (scaledFinitePrior T ν)) < u :=
  eventually_finiteRisk_on_compact_lt isCompact_Icc (fun _ ha ↦ ha.1) ν hG hu

#print axioms eventually_finiteRisk_on_compact_lt
#print axioms eventually_finiteRisk_compact_trial_lt
end
end MathProofs.SequentialRobustLearning
