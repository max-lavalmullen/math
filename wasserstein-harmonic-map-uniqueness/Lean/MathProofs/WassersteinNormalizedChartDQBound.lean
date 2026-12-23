import MathProofs.WassersteinChartCoefficientDQBound
import MathProofs.WassersteinLocalizedDQEnergy

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff InnerProductSpace NNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "X" => SourceEuclidean d
local notation "E" => SourceEuclidean (d+1)

theorem chartCoefficient_normalized_DQ (i : Fin (d+1)) {g : X → ℝ}
    (gs : ContDiff ℝ ∞ g) {M : ℝ≥0}
    (h : LipschitzWith M (fderiv ℝ g)) {B : ℝ} (B0 : 0 ≤ B)
    (bi : ∀ x, ‖fderiv ℝ ((euclideanGraphChart i g gs.continuous).symm : E → E) x‖ ≤ B)
    (x z : E) {t : ℝ} (ht : t ≠ 0) :
    let C := euclideanGraphChart i g gs.continuous
    ‖graphDQCoeff (chartEnergyCoefficient C) (t•z) t⁻¹ x‖ ≤
      ((2*B)*(M * ‖graphHorizontal i‖^2 * ‖graphVertical i‖)) * ‖z‖ := by
  let C := euclideanGraphChart i g gs.continuous
  let Q : ℝ := (2*B)*(M * ‖graphHorizontal i‖^2 * ‖graphVertical i‖)
  change ‖graphDQCoeff (chartEnergyCoefficient C) (t•z) t⁻¹ x‖ ≤ Q*‖z‖
  rw [graphDQCoeff,norm_smul]
  have b := chartCoefficient_diff_bound i gs h B0 bi x (x+t•z)
  change ‖chartEnergyCoefficient C (x+t•z) - chartEnergyCoefficient C x‖ ≤
    Q*‖x+t•z-x‖ at b
  rw [add_sub_cancel_left,norm_smul] at b
  refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq ?_
  have hN : ‖t⁻¹‖ * ‖t‖ = 1 := by
    rw [← norm_mul,inv_mul_cancel₀ ht,norm_one]
  calc
    _ = (‖t⁻¹‖ * ‖t‖)*(Q*‖z‖) := by ring
    _ = _ := by rw [hN,one_mul]

#print axioms chartCoefficient_normalized_DQ
end
end WassersteinHarmonicMapUniqueness
