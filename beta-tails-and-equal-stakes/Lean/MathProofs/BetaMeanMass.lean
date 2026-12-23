import MathProofs.BetaMeanAffine
import MathProofs.BetaMeanDensity

/-! The exact unnormalized probabilities on either side of the shifted mean. -/
namespace BetaTails
open Set MeasureTheory

noncomputable section

theorem left_shifted_mean_mass {A κ δ : ℝ} (hA : 0 < A) :
    (∫ x in Ioo (0 : ℝ) (referenceMean A), betaKernel κ (A*κ+δ) x) =
      Real.exp (κ*betaLogPotential A (referenceMean A)) *
        ∫ s in Ioi (0 : ℝ), leftMeanBranchDensity A κ δ s := by
  rw [mean_left_affine_integral hA, left_level_integral_transform hA, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hu => left_mean_branch_jacobian hA hu)

theorem right_shifted_mean_mass {A κ δ : ℝ} (hA : 0 < A) :
    (∫ x in Ioo (referenceMean A) (1 : ℝ), betaKernel κ (A*κ+δ) x) =
      Real.exp (κ*betaLogPotential A (referenceMean A)) *
        ∫ s in Ioi (0 : ℝ), rightMeanBranchDensity A κ δ s := by
  rw [mean_right_affine_integral hA, right_level_integral_transform hA, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ hv => right_mean_branch_jacobian hA hv)

#print axioms left_shifted_mean_mass
#print axioms right_shifted_mean_mass
end
end BetaTails
