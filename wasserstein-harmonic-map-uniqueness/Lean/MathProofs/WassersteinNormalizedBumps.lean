import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Compactly supported smooth densities with exact mass, at any small
scale or with a uniform positive floor on a compact flux region. -/
open MeasureTheory Metric Set Function
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem normalized_bump_with_plateau (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (c : E) {r R : ℝ} (r0 : 0 < r) (rR : r < R) :
    ∃ (f : E → ℝ) (m : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ Integrable f μ ∧
      (∫ x, f x ∂μ) = 1 ∧ (∀ x, 0 ≤ f x) ∧ 0 < m ∧
      (∀ x ∈ closedBall c r, f x = m) ∧ tsupport f = closedBall c R := by
  let b : ContDiffBump c := ⟨r,R,r0,rR⟩
  refine ⟨b.normed μ,(∫ x, b x ∂μ)⁻¹,b.contDiff_normed,b.hasCompactSupport_normed,
    b.integrable_normed,b.integral_normed,b.nonneg_normed,inv_pos.mpr b.integral_pos,?_,
    b.tsupport_normed_eq⟩
  intro x hx
  rw [b.normed_def,b.one_of_mem_closedBall hx,one_div]

theorem normalized_bump_positive_near_compact (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (c : E) {K : Set E} (hK : IsCompact K) :
    ∃ (f : E → ℝ) (U : Set E) (m : ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Integrable f μ ∧ (∫ x, f x ∂μ) = 1 ∧ (∀ x, 0 ≤ f x) ∧ IsOpen U ∧
      K ⊆ U ∧ 0 < m ∧ ∀ x ∈ U, m ≤ f x := by
  obtain ⟨r,r0,hK'⟩ := hK.isBounded.subset_ball_lt 0 c
  obtain ⟨f,m,hs,hc,hi,hn,hp,hm,plateau,-⟩ :=
    normalized_bump_with_plateau μ c r0 (lt_add_one r)
  refine ⟨f,ball c r,m,hs,hc,hi,hn,hp,isOpen_ball,hK',hm,?_⟩
  exact fun x hx ↦ (plateau x (ball_subset_closedBall hx)).ge

#print axioms normalized_bump_with_plateau
#print axioms normalized_bump_positive_near_compact
end
end WassersteinHarmonicMapUniqueness
