import MathProofs.WassersteinHarmonicMapUniqueness
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded

/-! Real directional test functions for the weak continuity equation
give bounded continuous functionals on the phase-space L² coordinates. -/
open MeasureTheory
open scoped ContDiff ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section

variable {d q : ℕ}
abbrev Phase (d q : ℕ) := Coord d × Coord q

theorem directionalTest_memLp (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (ψ : Phase d q → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (e : Phase d q) :
    MemLp (fun z ↦ fderiv ℝ ψ z e) 2 ρ := by
  have hC : Continuous (fun z ↦ fderiv ℝ ψ z e) := by
    have H := hs.continuous_fderiv_apply (by simp)
    exact H.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B,hB⟩ := hC.bounded_above_of_compact_support (hc.fderiv_apply ℝ e)
  exact MemLp.of_bound hC.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

def directionalTestFunctional (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (ψ : Phase d q → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (e : Phase d q) : Lp ℝ 2 ρ →L[ℝ] ℝ :=
  innerSL ℝ ((directionalTest_memLp ρ ψ hs hc e).toLp fun z ↦ fderiv ℝ ψ z e)

theorem directionalTestFunctional_apply (ρ : Measure (Phase d q)) [IsFiniteMeasure ρ]
    (ψ : Phase d q → ℝ) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (e : Phase d q) (v : Lp ℝ 2 ρ) :
    directionalTestFunctional ρ ψ hs hc e v =
      ∫ z, fderiv ℝ ψ z e * v z ∂ρ := by
  unfold directionalTestFunctional
  rw [innerSL_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(directionalTest_memLp ρ ψ hs hc e).coeFn_toLp] with z hz
  rw [hz]
  exact mul_comm _ _

#print axioms directionalTestFunctional_apply
end
end WassersteinHarmonicMapUniqueness
