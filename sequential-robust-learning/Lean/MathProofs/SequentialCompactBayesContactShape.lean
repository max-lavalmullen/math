import MathProofs.SequentialFiniteEventualContactShape
import MathProofs.SequentialUniformTrialRisk
import MathProofs.SequentialFixedBand

/-! Direct application to the manuscript's actual compact-prior limit,
conditional only on the strict limiting shape and weak prior convergence. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section
set_option maxHeartbeats 1100000

def clippedCompactBayes {A : ℝ} (T : ℕ) (ν : ProbabilityMeasure (StrengthInterval A)) (t k : ℕ) : ℝ :=
  if t ∈ Finset.Icc 1 T ∧ k ≤ t then finiteBayes (scaledFinitePrior T ν) t k else 0

theorem clippedCompactBayes_admissible {A : ℝ} {T : ℕ} (hT : 0 < T)
    (hsmall : |A*localAccuracy T 1| < 1) (ν : ProbabilityMeasure (StrengthInterval A)) :
    CountForecastAdmissible (clippedCompactBayes T ν) := by
  intro t k
  by_cases h : t ∈ Finset.Icc 1 T ∧ k ≤ t
  · simpa only [clippedCompactBayes,if_pos h] using finiteBayes_onDates_admissible hT hsmall ν h.1 h.2
  · simp only [clippedCompactBayes,if_neg h]
    norm_num

theorem finiteRisk_clippedCompactBayes {A : ℝ} (T : ℕ) (ν : ProbabilityMeasure (StrengthInterval A)) (x : ℝ) :
    finiteRisk T x (clippedCompactBayes T ν) = finiteRisk T x (finiteBayes (scaledFinitePrior T ν)) := by
  unfold finiteRisk
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro k hk
  rw [clippedCompactBayes,if_pos ⟨ht,Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩]

theorem eventual_compactBayes_shape {A : ℝ}
    {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {l r R m : ℝ} (hl : 0 ≤ l) (hr : r < R) (hm : 0 < m)
    (g₁ g₂ : ℝ → ℝ)
    (hg₁ : ∀ t ∈ Icc l R, HasDerivAt (fun x ↦ gaussianRisk x (gaussianBayes (scaledGaussianPrior ν))) (g₁ t) t)
    (hg₂ : ∀ t ∈ Icc l R, HasDerivAt g₁ (g₂ t) t)
    (hG : ∀ t ∈ Icc l R, g₂ t ≤ -m) :
    ∀ᶠ T in atTop, StrictConcaveOn ℝ (Icc l r)
      (fun x ↦ finiteRisk T (localAccuracy T x) (finiteBayes (scaledFinitePrior T (μ T)))) := by
  let d := fun T ↦ clippedCompactBayes T (μ T)
  have hd : ∀ᶠ T in atTop, CountForecastAdmissible (d T) := by
    filter_upwards [eventually_gt_atTop (0:ℕ),compactPrior_eventually_small (A := A)] with T hT hS
    exact clippedCompactBayes_admissible hT hS (μ T)
  have hp : Icc l R ⊆ Ici (0:ℝ) := fun _ h ↦ hl.trans h.1
  have hU (e : ℝ) (he : 0 < e) := eventually_finiteRisk_uniform_on_compact hμ isCompact_Icc hp he
  have h : ∀ᶠ T in atTop, StrictConcaveOn ℝ (Icc l r) (finiteFamilyRisk d T) :=
    eventual_finiteFamily_strictConcave hl hr le_rfl hm hd hg₁ hg₂ hG (fun e he ↦ by
      filter_upwards [hU e he] with T hT x hx
      simpa only [finiteFamilyRisk,d,finiteRisk_clippedCompactBayes] using (hT x hx).le)
  filter_upwards [h] with T hT
  have hEq : finiteFamilyRisk d T = fun x ↦
      finiteRisk T (localAccuracy T x) (finiteBayes (scaledFinitePrior T (μ T))) :=
    funext (fun x ↦ finiteRisk_clippedCompactBayes T (μ T) (localAccuracy T x))
  rwa [←hEq]

theorem eventual_compactBayes_decreasing {A : ℝ}
    {μ : ℕ → ProbabilityMeasure (StrengthInterval A)}
    {ν : ProbabilityMeasure (StrengthInterval A)} (hμ : Tendsto μ atTop (𝓝 ν))
    {l r R m : ℝ} (hl : 0 ≤ l) (hr : r < R) (hm : 0 < m)
    (g₁ : ℝ → ℝ)
    (hg₁ : ∀ t ∈ Icc l R, HasDerivAt (fun x ↦ gaussianRisk x (gaussianBayes (scaledGaussianPrior ν))) (g₁ t) t)
    (hG : ∀ t ∈ Icc l R, g₁ t ≤ -m) :
    ∀ᶠ T in atTop, StrictAntiOn
      (fun x ↦ finiteRisk T (localAccuracy T x) (finiteBayes (scaledFinitePrior T (μ T)))) (Icc l r) := by
  let d := fun T ↦ clippedCompactBayes T (μ T)
  have hd : ∀ᶠ T in atTop, CountForecastAdmissible (d T) := by
    filter_upwards [eventually_gt_atTop (0:ℕ),compactPrior_eventually_small (A := A)] with T hT hS
    exact clippedCompactBayes_admissible hT hS (μ T)
  have hp : Icc l R ⊆ Ici (0:ℝ) := fun _ h ↦ hl.trans h.1
  have hU (e : ℝ) (he : 0 < e) := eventually_finiteRisk_uniform_on_compact hμ isCompact_Icc hp he
  have h : ∀ᶠ T in atTop, StrictAntiOn (finiteFamilyRisk d T) (Icc l r) :=
    eventual_finiteFamily_strictAnti hl hr le_rfl hm hd hg₁ hG (fun e he ↦ by
      filter_upwards [hU e he] with T hT x hx
      simpa only [finiteFamilyRisk,d,finiteRisk_clippedCompactBayes] using (hT x hx).le)
  filter_upwards [h] with T hT
  have hEq : finiteFamilyRisk d T = fun x ↦
      finiteRisk T (localAccuracy T x) (finiteBayes (scaledFinitePrior T (μ T))) :=
    funext (fun x ↦ finiteRisk_clippedCompactBayes T (μ T) (localAccuracy T x))
  rwa [←hEq]

#print axioms eventual_compactBayes_shape
#print axioms eventual_compactBayes_decreasing
end
end MathProofs.SequentialRobustLearning
