import MathProofs.WassersteinJointKernelTests
import MathProofs.WassersteinDualLowerAssembly

/-! Exact source and target normalization in the kernel dual action. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d q : ℕ} {K : Set (Coord q)} {Ω : Set (SourceEuclidean d)}
local notation "X" => SourceEuclidean d
local notation "Y" => Coord q
local notation "H" => EuclideanSpace ℝ (Fin q)
local notation "ℒ" => (volume : Measure X)
local notation "V" => Measure.restrict ℒ (sourceBall d)
local notation "U" => Measure.restrict ℒ Ω
local notation "eH" => dualEuclidean q

def kernelDualPenalty (κ : Kernel X Y) (G : X×Y → Fin d → H) (x z : X) : ℝ :=
  (∫ y, ‖directionSum (G (x,y)) z‖^2 ∂κ x)/2

theorem kernelDualPenalty_integral [IsFiniteMeasure U]
    (κ : Kernel X Y) [IsMarkovKernel κ] (G : X×Y → Fin d → H)
    (ig : Integrable (fun p : X×(X×Y) ↦ ‖directionSum (G p.2) p.1‖^2)
      ((V).prod ((U).compProd κ)))
    (inorm : Integrable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) (dualPairMeasure Ω)) :
    (∫ p : X×X, kernelDualPenalty κ G p.1 p.2 ∂dualPairMeasure Ω) =
      lmtvCd d * (∫ p, ∑ i, ‖G p i‖^2 ∂(U).compProd κ)/2 := by
  have M := integrated_unitBall_hilbert_norm_sq ((U).compProd κ) G ig
  rw [integral_prod _ ig] at M
  change Integrable _ ((U).prod V) at inorm
  change (∫ p : X×X, kernelDualPenalty κ G p.1 p.2 ∂(U).prod V) = _
  rw [integral_prod_symm _ inorm]
  calc
    _ = (∫ z, ∫ p : X×Y, ‖directionSum (G p) z‖^2 ∂(U).compProd κ ∂V) / 2 := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards [ig.prod_right_ae] with z hz
      rw [Measure.integral_compProd hz]
      exact integral_div _ _
    _ = _ := by rw [M]

theorem kernelDualPenalty_limit (hd : 0 < d) (hΩ : IsOpen Ω) [IsFiniteMeasure U]
    (κ : Kernel X Y) [IsMarkovKernel κ] (G : X×Y → Fin d → H)
    (ig : Integrable (fun p : X×(X×Y) ↦ ‖directionSum (G p.2) p.1‖^2)
      ((V).prod ((U).compProd κ)))
    (mN : Measurable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2))
    (iN : Integrable (fun p : X×X ↦ kernelDualPenalty κ G p.1 p.2) (dualPairMeasure Ω)) :
    Tendsto (fun t : ℝ ↦ (∫ p, metricDualPair Ω t (kernelDualPenalty κ G) p ∂dualPairMeasure Ω)/
      lmtvCd d) (𝓝[>] 0) (𝓝 ((∫ p, ∑ i, ‖G p i‖^2 ∂(U).compProd κ)/2)) := by
  have T := (moving_metricDualPair_integral_tendsto hΩ (kernelDualPenalty κ G) mN iN).div_const
    (lmtvCd d)
  rw [kernelDualPenalty_integral κ G ig iN] at T
  convert T using 2
  field_simp [(lmtvCd_pos hd).ne'] <;> ring

#print axioms kernelDualPenalty_integral
#print axioms kernelDualPenalty_limit
end
end WassersteinHarmonicMapUniqueness
