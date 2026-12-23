import MathProofs.SequentialTwoContactWeakLimit
import MathProofs.SequentialCompactConcentrationTransfer

/-! Any compactly represented sequence of finite optimal priors converges
to the unique Gaussian optimizer when the two-contact saddle is strict. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1400000

theorem scaledGaussianPrior_injective {M : ℝ} :
    Function.Injective (scaledGaussianPrior (A := M)) := by
  intro q r h
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  have he : MeasurableEmbedding (Subtype.val : StrengthInterval M → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hs' := he.measurableSet_image' hs
  have hs'' : Subtype.val ⁻¹' (Subtype.val '' s) = s :=
    Subtype.val_injective.preimage_image s
  have hh := congrArg (fun μ : Measure ℝ ↦ μ (Subtype.val '' s)) h
  simpa only [scaledGaussianPrior,Measure.map_apply he.measurable hs',hs''] using hh

theorem eventually_concentrated_optimal_weak_limit {A M ℓ L η V b : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ : 0 < ℓ) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ L)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    (hs : ∀ a ≥ 0, a ≠ 0 → a ≠ b →
      gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V)
    (hb₀ : 0 < b) (hbM : b ≤ M)
    (q₀ : ProbabilityMeasure (StrengthInterval M))
    (hUnique : ∀ q : ProbabilityMeasure (StrengthInterval M),
      gaussianBayesValue (scaledGaussianPrior q) = V → scaledGaussianPrior q = scaledGaussianPrior q₀)
    {i : ℕ → ℕ} (hi : StrictMono i) (q : ℕ → ProbabilityMeasure (StrengthInterval M))
    (hopt : ∀ᶠ n in atTop, isFiniteOptimalPrior (i n) (scaledFinitePrior (i n) (q n))) :
    Tendsto q atTop (𝓝 q₀) := by
  have hM : 0 ≤ M := hb₀.le.trans hbM
  let x₀ : StrengthInterval M := ⟨0,le_rfl,hM⟩
  let x₁ : StrengthInterval M := ⟨b,hb₀.le,hbM⟩
  let S : Set (StrengthInterval M) := Subtype.val ⁻¹' Iio (b/2)
  have hS : IsOpen S := isOpen_Iio.preimage continuous_subtype_val
  have hS₀ : S ∈ 𝓝 x₀ := hS.mem_nhds (show (0:ℝ) < b/2 by linarith)
  have hS₁ : Sᶜ ∈ 𝓝 x₁ := by
    have hO : IsOpen (Subtype.val ⁻¹' Ioi (b/2) : Set (StrengthInterval M)) :=
      isOpen_Ioi.preimage continuous_subtype_val
    refine Filter.mem_of_superset (hO.mem_nhds (show b/2 < b by linarith : x₁ ∈ _)) ?_
    exact fun x hx ↦ not_lt.mpr (show b/2 < (x:ℝ) from hx).le
  have hC (U : Set (StrengthInterval M)) (hU : IsOpen U) (hU₀ : x₀ ∈ U) (hU₁ : x₁ ∈ U) :
      Tendsto (fun n ↦ (q n : Measure _).real Uᶜ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have H := eventual_compactOptimal_contact_concentration ν hℓ hη hm hV hB hG hs
      ⟨hb₀.le,hbM⟩ hM hU hU₀ hU₁ hε
    filter_upwards [hi.tendsto_atTop.eventually H,hopt] with n hn hqn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    exact hn _ hqn
  have hVal := finiteValue_tendsto_of_compact_gaussian_saddle ν hℓ hη hm hV hB hG
  rw [Filter.tendsto_def]
  intro O hO
  by_contra h
  obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨m,hm',j,hj,hlim⟩ := exists_two_contact_weak_subseq (q ∘ k) S hS.measurableSet hS₀ hS₁
    (fun U hU hU₀ hU₁ ↦ (hC U hU hU₀ hU₁).comp hk.tendsto_atTop)
  have hOpt : ∀ᶠ n in atTop, isFiniteOptimalPrior (i ((k ∘ j) n))
      (scaledFinitePrior (i ((k ∘ j) n)) ((q ∘ k ∘ j) n)) :=
    (hk.comp hj).tendsto_atTop.eventually hopt
  have hBV := gaussianBayesValue_eq_of_subseq_finiteOptimal (hi.comp (hk.comp hj)) hlim hOpt hVal
  have hEq := scaledGaussianPrior_injective (hUnique _ hBV)
  rw [hEq] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually hO).exists
  exact hbad (j n) hn

#print axioms scaledGaussianPrior_injective
#print axioms eventually_concentrated_optimal_weak_limit
end
end MathProofs.SequentialRobustLearning
