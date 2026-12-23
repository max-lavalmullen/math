import MathProofs.SequentialOptimalContactBound
import MathProofs.SequentialMovingBayesValue

/-! Represent arbitrary physical optimal priors by genuine probability
measures on one common compact interval. No truncation of mass occurs. -/
open scoped Topology
open Filter Set MeasureTheory
namespace MathProofs.SequentialRobustLearning
noncomputable section

def compactStrengthClip (T : ℕ) (M : ℝ) (hM : 0 ≤ M) (x : ℝ) : StrengthInterval M :=
  ⟨min M (max 0 (x*Real.sqrt (T:ℝ))),le_min hM (le_max_left _ _),min_le_left _ _⟩

theorem measurable_compactStrengthClip (T : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    Measurable (compactStrengthClip T M hM) :=
  (measurable_const.min (measurable_const.max (measurable_id.mul_const _))).subtype_mk

def compactLatentPrior (T : ℕ) (M : ℝ) (hM : 0 ≤ M) (μ : Measure ℝ) (hμ : FinitePrior μ) :
    ProbabilityMeasure (StrengthInterval M) :=
  ProbabilityMeasure.map (⟨μ,hμ.1⟩ : ProbabilityMeasure ℝ) (measurable_compactStrengthClip T M hM).aemeasurable

theorem scaledFinitePrior_compactLatent (T : ℕ) (hT : 0 < T) {M : ℝ} (hM : 0 ≤ M)
    {μ : Measure ℝ} (hμ : FinitePrior μ) (h : ∀ᵐ x ∂μ, x*Real.sqrt (T:ℝ) ≤ M) :
    scaledFinitePrior T (compactLatentPrior T M hM μ hμ) = μ := by
  rw [scaledFinitePrior,compactLatentPrior,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (show Measurable (fun x : StrengthInterval M ↦ localAccuracy T x)
      from measurable_subtype_coe.div_const _) (measurable_compactStrengthClip T M hM)]
  change Measure.map _ μ = μ
  refine Eq.trans (b := Measure.map id μ) ?_ (Measure.map_id (μ := μ))
  apply Measure.map_congr
  have hs : 0 < Real.sqrt (T:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  filter_upwards [strength_ae μ hμ,h] with x hx hX
  change min M (max 0 (x*Real.sqrt (T:ℝ))) / Real.sqrt (T:ℝ) = x
  rw [max_eq_right (mul_nonneg hx.1 hs.le),min_eq_right hX]
  exact mul_div_cancel_right₀ _ hs.ne'

theorem eventually_finiteOptimal_has_fixedCompact_representation {A ℓ₀ L₀ η V : ℝ}
    (ν : ProbabilityMeasure (StrengthInterval A)) (hℓ₀ : 0 < ℓ₀) (hη : 0 < η)
    (hm : η ≤ (ν : Measure _).real (scaledStrengthBand A ℓ₀ L₀)) (hV : 0 < V)
    (hB : gaussianBayesValue (scaledGaussianPrior ν) = V)
    (hG : ∀ a ≥ 0, gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) ≤ V)
    {b : ℝ} (hb : 0 < b)
    (hs : ∀ a ≥ 0, a ≠ 0 → a ≠ b →
      gaussianRisk a (gaussianBayes (scaledGaussianPrior ν)) < V) :
    ∃ M ≥ (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ μ, isFiniteOptimalPrior T μ →
      ∃ q : ProbabilityMeasure (StrengthInterval M), scaledFinitePrior T q = μ := by
  obtain ⟨M,hM,H⟩ :=
    eventually_finiteOptimal_prior_contacts_bounded ν hℓ₀ hη hm hV hB hG hb hs
  refine ⟨M,hM,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with T h hT μ hμ
  exact ⟨compactLatentPrior T M hM μ hμ.1, scaledFinitePrior_compactLatent T hT hM hμ.1
    ((h μ hμ).mono (fun _ h ↦ h.le))⟩

#print axioms eventually_finiteOptimal_has_fixedCompact_representation
end
end MathProofs.SequentialRobustLearning
