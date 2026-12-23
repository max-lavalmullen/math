import MathProofs.BetaLikelihood
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The law of the positive energy level under a strict exponential tilt. -/
namespace BetaTails
open MeasureTheory Set

noncomputable section

/-- The tilt used in the mean-branch comparison. On nonnegative levels, the
positive tilt multiplier is bounded by one, even when the test is unbounded. -/
theorem positive_level_exponential_tilt
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) {t : ℝ} (ht : 0 < t)
    (hae : ∀ᵐ s ∂μ, s ∈ Ici (0 : ℝ)) (hmono : MonotoneOn f (Ici 0))
    {A B : Set ℝ} (hA : 0 < μ A) (hB : 0 < μ B)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y ∧ f x < f y) :
    (∫ s, f s * Real.exp (-t*s) ∂μ) / (∫ s, Real.exp (-t*s) ∂μ) <
      ∫ s, f s ∂μ := by
  let g (s : ℝ) := Real.exp (-t*s)
  have hmeas : AEStronglyMeasurable g μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ s ∂μ, ‖g s‖ ≤ 1 := by
    filter_upwards [hae] with s hs
    have hs' : 0 ≤ s := hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hs')
  have hg : Integrable g μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas hbound
  have hgf := hf.bdd_mul' hmeas hbound
  have hfg : Integrable (fun s => f s * g s) μ := by simpa only [mul_comm] using hgf
  have hgpos (s : ℝ) : 0 < g s := Real.exp_pos _
  have hden : 0 < ∫ s, g s ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun s => (hgpos s).le) hg).2
    have hsup : Function.support g = Set.univ := by
      ext s
      exact iff_true_intro (hgpos s).ne'
    simp [hsup]
  have hanti : StrictAnti g := by
    intro a b hab
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_neg_of_pos ht))
  apply strict_tilt_expectation μ hf hg hfg hden measurableSet_Ici hae hmono
    (hanti.antitone.antitoneOn _) hA hB
  intro x hx y hy
  have h := hsep x hx y hy
  exact ⟨h.2,hanti h.1⟩

#print axioms positive_level_exponential_tilt
end
end BetaTails
