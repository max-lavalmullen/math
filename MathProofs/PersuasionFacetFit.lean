import MathProofs.PersuasionRationalFacetCrossing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A quantitative local facet fit: Cramer's formula is exact and Lipschitz
on a neighborhood of each nonsingular crossing system. -/

open scoped BigOperators Topology
namespace JointPriorBiasPersuasion
open Set Metric Filter
noncomputable section

variable {J E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev FitData (J : Type*) := (J → J → ℝ) × (J → ℝ)

def fitCoefficients (x : FitData J) : J → ℝ :=
  fun j ↦ (Matrix.of x.1).cramer x.2 j / (Matrix.of x.1).det

theorem det_contDiff_of_entries (M : E → Matrix J J ℝ)
    (h : ∀ i j, ContDiff ℝ 1 (fun x ↦ M x i j)) :
    ContDiff ℝ 1 (fun x ↦ (M x).det) := by
  simp only [Matrix.det_apply]
  apply ContDiff.sum
  intro p _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply ContDiff.mul contDiff_const
  exact contDiff_prod (fun i _ ↦ h _ _)

theorem fit_contDiffAt (x : FitData J) (hx : (Matrix.of x.1).det ≠ 0) :
    ContDiffAt ℝ 1 (fitCoefficients (J:=J)) x := by
  apply contDiffAt_pi'
  intro j
  have hnum : ContDiff ℝ 1 (fun y : FitData J ↦ ((Matrix.of y.1).updateCol j y.2).det) :=
    det_contDiff_of_entries (fun y : FitData J ↦ (Matrix.of y.1).updateCol j y.2)
      (fun i k ↦ by
        simp only [Matrix.updateCol_apply, Matrix.of_apply]
        split_ifs
        · fun_prop
        · fun_prop)
  have hden : ContDiff ℝ 1 (fun y : FitData J ↦ (Matrix.of y.1).det) :=
    det_contDiff_of_entries (fun y : FitData J ↦ Matrix.of y.1)
      (fun i k ↦ by change ContDiff ℝ 1 (fun y : FitData J ↦ y.1 i k); fun_prop)
  simpa only [fitCoefficients, Matrix.cramer_apply] using hnum.contDiffAt.div hden.contDiffAt hx

theorem normalized_fit_exact (x : FitData J) (hx : (Matrix.of x.1).det ≠ 0) :
    (Matrix.of x.1).mulVec (fitCoefficients x) = x.2 := by
  have h : fitCoefficients x = (Matrix.of x.1).det⁻¹ • (Matrix.of x.1).cramer x.2 := by
    funext j
    simp [fitCoefficients,div_eq_mul_inv,mul_comm]
  rw [h, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hx, one_smul]

theorem normalized_fit_lipschitz_near (x : FitData J) (hx : (Matrix.of x.1).det ≠ 0) :
    ∃ K : NNReal, ∃ r > 0,
      (∀ y ∈ ball x r, (Matrix.of y.1).det ≠ 0) ∧
      LipschitzOnWith K (fitCoefficients (J:=J)) (ball x r) := by
  obtain ⟨K,s,hs,hL⟩ := (fit_contDiffAt x hx).exists_lipschitzOnWith
  have hc : Continuous (fun x : FitData J ↦ (Matrix.of x.1).det) :=
    (det_contDiff_of_entries (fun x : FitData J ↦ Matrix.of x.1)
      (fun _ _ ↦ by change ContDiff ℝ 1 (fun x : FitData J ↦ x.1 _ _); fun_prop)).continuous
  let V : Set (FitData J) := {y | (Matrix.of y.1).det ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun hc continuous_const
  have hVn := hV.mem_nhds hx
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hVn)
  refine ⟨K,r,hr,fun y hy ↦ (hsub hy).2,hL.mono (fun y hy ↦ (hsub hy).1)⟩

#print axioms normalized_fit_exact
#print axioms normalized_fit_lipschitz_near

end
end JointPriorBiasPersuasion
