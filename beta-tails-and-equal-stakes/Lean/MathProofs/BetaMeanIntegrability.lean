import MathProofs.BetaMeanMass
import MathProofs.BetaTails

/-! Bochner finiteness of the two matched-level branch densities. -/
namespace BetaTails
open Set MeasureTheory

noncomputable section

theorem left_mean_branch_integrable {A κ δ : ℝ} (hA : 0 < A)
    (hκ : 0 < κ) (hβ : 0 < A*κ+δ) :
    IntegrableOn (leftMeanBranchDensity A κ δ) (Ioi (0 : ℝ)) := by
  let c := Real.exp (κ*betaLogPotential A (referenceMean A))
  have hc : 0 < c := Real.exp_pos _
  have hker := (betaKernel_integrable hκ hβ).1
  have hleft : IntegrableOn (betaKernel κ (A*κ+δ)) (Ioo (0 : ℝ) (referenceMean A)) :=
    hker.mono_set (fun _ hx => ⟨hx.1,hx.2.le.trans (referenceMean_mem hA).2.le⟩)
  have hchange := (mean_left_affine_integrable hA (betaKernel κ (A*κ+δ))).1 hleft
  apply (left_level_integrable_transform hA _).2
  refine (hchange.const_mul c⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  change c⁻¹ * (referenceMean A * betaKernel κ (A*κ+δ) (referenceMean A*(1-u))) = _
  rw [left_mean_branch_jacobian hA hu]
  change c⁻¹ * (c * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem right_mean_branch_integrable {A κ δ : ℝ} (hA : 0 < A)
    (hκ : 0 < κ) (hβ : 0 < A*κ+δ) :
    IntegrableOn (rightMeanBranchDensity A κ δ) (Ioi (0 : ℝ)) := by
  let c := Real.exp (κ*betaLogPotential A (referenceMean A))
  have hc : 0 < c := Real.exp_pos _
  have hker := (betaKernel_integrable hκ hβ).1
  have hright : IntegrableOn (betaKernel κ (A*κ+δ)) (Ioo (referenceMean A) (1 : ℝ)) :=
    hker.mono_set (fun _ hx => ⟨(referenceMean_mem hA).1.trans hx.1,hx.2.le⟩)
  have hchange := (mean_right_affine_integrable hA (betaKernel κ (A*κ+δ))).1 hright
  apply (right_level_integrable_transform hA _).2
  refine (hchange.const_mul c⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  change c⁻¹ * (referenceMean A * betaKernel κ (A*κ+δ) (referenceMean A*(1+v))) = _
  rw [right_mean_branch_jacobian hA hv]
  change c⁻¹ * (c * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

#print axioms left_mean_branch_integrable
#print axioms right_mean_branch_integrable
end
end BetaTails
