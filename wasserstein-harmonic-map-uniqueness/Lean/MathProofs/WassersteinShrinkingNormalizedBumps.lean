import MathProofs.WassersteinNormalizedBumps
import Mathlib.Analysis.SpecificLimits.Basic

/-! Concrete normalized spatial and temporal bumps at a positive sequence
of scales staying below any prescribed initial radius. -/
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def regularizationRadius (R : ℝ) (n : ℕ) := R * (1 / ((n : ℝ)+1))

theorem regularizationRadius_pos {R : ℝ} (hR : 0 < R) (n : ℕ) :
    0 < regularizationRadius R n := by
  unfold regularizationRadius
  positivity

theorem regularizationRadius_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    regularizationRadius R n ≤ R := by
  unfold regularizationRadius
  apply mul_le_of_le_one_right hR
  exact (div_le_one (by positivity)).mpr (by have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg n; linarith)

theorem regularizationRadius_tendsto (R : ℝ) :
    Tendsto (regularizationRadius R) atTop (𝓝 0) := by
  simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R

theorem regularizationRadius_tendsto_pos {R : ℝ} (hR : 0 < R) :
    Tendsto (regularizationRadius R) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨regularizationRadius_tendsto R,
    Eventually.of_forall (regularizationRadius_pos hR)⟩

theorem shrinking_normalized_bumps (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {R : ℝ} (hR : 0 < R) :
    ∃ χ : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n, HasCompactSupport (χ n)) ∧ (∀ n z, 0 ≤ χ n z) ∧
      (∀ n, (∫ z, χ n z ∂μ) = 1) ∧
      ∀ n, tsupport (χ n) = closedBall 0 (regularizationRadius R n) := by
  have B (n : ℕ) :
      ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ z, 0 ≤ χ z) ∧ (∫ z, χ z ∂μ) = 1 ∧
        tsupport χ = closedBall 0 (regularizationRadius R n) := by
    have p := regularizationRadius_pos hR n
    obtain ⟨f,_,fs,fc,_,fn,fp,_,_,fS⟩ := normalized_bump_with_plateau μ (0:E)
      (r:=regularizationRadius R n/2) (R:=regularizationRadius R n) (by positivity) (by linarith)
    exact ⟨f,fs,fc,fp,fn,fS⟩
  choose χ hs hc hp hn hS using B
  exact ⟨χ,hs,hc,hp,hn,hS⟩

#print axioms regularizationRadius_tendsto_pos
#print axioms shrinking_normalized_bumps
end
end WassersteinHarmonicMapUniqueness
