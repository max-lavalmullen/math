import MathProofs.WassersteinGreenBoundaryRepresentation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Convergence of the canonical harmonic-measure pairing with an
ambient smooth test follows from dominated convergence of the Green
pairing on a common comparison region. A chart/domain exhaustion and
its Green limit must still be established separately. -/
open Set Filter Metric MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology ContDiff InnerProductSpace
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean (d+1)
local notation "ℒ" => (volume : Measure E)

set_option maxHeartbeats 1450000 in
theorem canonical_boundary_pairing_limit_of_dominated_Green {D : ℕ → Set E}
    {Ω : Set E} (oD : ∀ n, IsOpen (D n)) (oΩ : IsOpen Ω)
    {R : ℝ} (hR : 0 ≤ R) (subD : ∀ n, D n ⊆ closedBall 0 R)
    (subΩ : Ω ⊆ closedBall 0 R)
    (κ : ∀ n, Kernel (D n) (frontier (D n))) [∀ n, IsMarkovKernel (κ n)]
    (repκ : ∀ n, CanonicalWeakLiftKernel (κ n))
    (η : Kernel Ω (frontier Ω)) [IsMarkovKernel η] (repη : CanonicalWeakLiftKernel η)
    (hd : 2 ≤ d+1) (pD : ∀ n, D n) (p : Ω) {f : E → ℝ}
    (fs : ContDiff ℝ ∞ f) (fc : HasCompactSupport f)
    (awayD : ∀ n, (pD n:E) ∉ tsupport f) (away : (p:E) ∉ tsupport f)
    {B : E → ℝ} (BI : Integrable B ℒ)
    (M : ∀ n, AEStronglyMeasurable
      ((D n).indicator (fun x ↦ canonicalGreenCandidate (oD n) (κ n) (pD n) x * Δ f x)) ℒ)
    (bound : ∀ n, ∀ᵐ x ∂ℒ, ‖(D n).indicator
      (fun y ↦ canonicalGreenCandidate (oD n) (κ n) (pD n) y * Δ f y) x‖ ≤ B x)
    (limit : ∀ᵐ x ∂ℒ, Tendsto (fun n ↦ (D n).indicator
      (fun y ↦ canonicalGreenCandidate (oD n) (κ n) (pD n) y * Δ f y) x) atTop
      (𝓝 (Ω.indicator (fun y ↦ canonicalGreenCandidate oΩ η p y * Δ f y) x))) :
    Tendsto (fun n ↦ ∫ y : frontier (D n), f y ∂κ n (pD n)) atTop
      (𝓝 (∫ y : frontier Ω, f y ∂η p)) := by
  have Z := tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall M)
    (Eventually.of_forall bound) BI limit
  have A (n : ℕ) :
      (∫ y : frontier (D n), f y ∂κ n (pD n)) = (fundamentalFluxConstant (d+1))⁻¹ *
        ∫ x, (D n).indicator (fun y ↦ canonicalGreenCandidate (oD n) (κ n) (pD n) y * Δ f y) x ∂ℒ := by
    rw [integral_indicator (oD n).measurableSet]
    exact canonical_boundary_integral_via_Green_away_from_support (oD n) hR (subD n)
      (κ n) (repκ n) hd (pD n) fs fc (awayD n)
  rw [canonical_boundary_integral_via_Green_away_from_support oΩ hR subΩ η repη hd p fs fc away]
  rw [← integral_indicator oΩ.measurableSet]
  exact (tendsto_const_nhds.mul Z).congr' (Eventually.of_forall fun n ↦ (A n).symm)

#print axioms canonical_boundary_pairing_limit_of_dominated_Green
end
end WassersteinHarmonicMapUniqueness
