import MathProofs.BetaMeanJacobian

/-! The transformed branch densities appearing in the mean comparison. -/
namespace BetaTails
open Set

noncomputable section

def leftMeanBranchDensity (A κ δ s : ℝ) : ℝ :=
  Real.exp (-κ*s) * (1-referenceMean A*(1-leftAtLevel A s))^δ / leftAtLevel A s

def rightMeanBranchDensity (A κ δ s : ℝ) : ℝ :=
  Real.exp (-κ*s) * (1-referenceMean A*(1+rightAtLevel A s))^δ / rightAtLevel A s

theorem branch_odds_identity {A κ δ s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    leftMeanBranchDensity A κ δ s =
      meanOddsWeight A δ s * rightMeanBranchDensity A κ δ s := by
  let u := leftAtLevel A s
  let v := rightAtLevel A s
  let m := referenceMean A
  have hu : u ∈ Ioo 0 1 := (leftAtLevel_spec hA hs).1
  have hv : v ∈ Ioo 0 A := (rightAtLevel_spec hA hs).1
  have hL : 0 < 1-m*(1-u) := sub_pos.mpr (left_affine_coordinate_mem hA hu).2
  have hR : 0 < 1-m*(1+v) := sub_pos.mpr (right_affine_coordinate_mem hA hv).2
  have hr : (A+u)/(A-v) = (1-m*(1-u))/(1-m*(1+v)) := by
    apply (div_eq_div_iff (sub_pos.mpr hv.2).ne' hR.ne').2
    unfold m referenceMean
    field_simp [show A+1 ≠ 0 by linarith]
    <;> ring
  change Real.exp (-κ*s) * (1-m*(1-u))^δ/u =
    (v/u * ((A+u)/(A-v))^δ) * (Real.exp (-κ*s) * (1-m*(1+v))^δ/v)
  rw [hr, Real.div_rpow hL.le hR.le]
  field_simp [hu.1.ne',hv.1.ne', (Real.rpow_pos_of_pos hR δ).ne']
  <;> ring

theorem left_mean_branch_jacobian {A κ δ u : ℝ} (hA : 0 < A) (hu : u ∈ Ioo 0 1) :
    referenceMean A * betaKernel κ (A*κ+δ) (referenceMean A*(1-u)) =
      Real.exp (κ*betaLogPotential A (referenceMean A)) *
        (((A+1)*u/((1-u)*(A+u))) * leftMeanBranchDensity A κ δ (leftLevel A u)) := by
  let m := referenceMean A
  let x := m*(1-u)
  have hx : x ∈ Ioo 0 1 := left_affine_coordinate_mem hA hu
  have hb := betaKernel_factor_potential (κ := κ) (A := A) (δ := δ) hx
  have hg : m / (x*(1-x)) = (A+1)/((1-u)*(A+u)) := by
    apply (div_eq_div_iff (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
      (mul_pos (sub_pos.mpr hu.2) (add_pos hA hu.1)).ne').2
    unfold x m referenceMean
    field_simp [show A+1 ≠ 0 by linarith]
    <;> ring
  have hp : betaLogPotential A x = betaLogPotential A m - leftLevel A u :=
    left_potential_identity hA hu
  have he : Real.exp (κ*betaLogPotential A x) =
      Real.exp (κ*betaLogPotential A m) * Real.exp (-κ*leftLevel A u) := by
    rw [← Real.exp_add,hp]
    congr 1
    ring
  have hk := (eq_div_iff (mul_pos hx.1 (sub_pos.mpr hx.2)).ne').2 hb
  change m * betaKernel κ (A*κ+δ) x = _
  rw [hk,he, leftMeanBranchDensity,leftAtLevel_leftLevel hA hu]
  change m * ((Real.exp (κ*betaLogPotential A m) * Real.exp (-κ*leftLevel A u)) *
    (1-x)^δ / (x*(1-x))) = _
  rw [show m * ((Real.exp (κ*betaLogPotential A m) * Real.exp (-κ*leftLevel A u)) *
    (1-x)^δ / (x*(1-x))) = (m/(x*(1-x))) *
      ((Real.exp (κ*betaLogPotential A m) * Real.exp (-κ*leftLevel A u))*(1-x)^δ) by ring, hg]
  change _ = Real.exp (κ*betaLogPotential A m) *
      (((A+1)*u/((1-u)*(A+u))) * (Real.exp (-κ*leftLevel A u) * (1-x)^δ/u))
  field_simp [hu.1.ne', (sub_pos.mpr hu.2).ne', (add_pos hA hu.1).ne']
  <;> ring

theorem right_mean_branch_jacobian {A κ δ v : ℝ} (hA : 0 < A) (hv : v ∈ Ioo 0 A) :
    referenceMean A * betaKernel κ (A*κ+δ) (referenceMean A*(1+v)) =
      Real.exp (κ*betaLogPotential A (referenceMean A)) *
        (((A+1)*v/((1+v)*(A-v))) * rightMeanBranchDensity A κ δ (rightLevel A v)) := by
  let m := referenceMean A
  let x := m*(1+v)
  have hx : x ∈ Ioo 0 1 := right_affine_coordinate_mem hA hv
  have hb := betaKernel_factor_potential (κ := κ) (A := A) (δ := δ) hx
  have hg : m / (x*(1-x)) = (A+1)/((1+v)*(A-v)) := by
    apply (div_eq_div_iff (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
      (mul_pos (add_pos zero_lt_one hv.1) (sub_pos.mpr hv.2)).ne').2
    unfold x m referenceMean
    field_simp [show A+1 ≠ 0 by linarith]
    <;> ring
  have hp : betaLogPotential A x = betaLogPotential A m - rightLevel A v :=
    right_potential_identity hA hv
  have he : Real.exp (κ*betaLogPotential A x) =
      Real.exp (κ*betaLogPotential A m) * Real.exp (-κ*rightLevel A v) := by
    rw [← Real.exp_add,hp]
    congr 1
    ring
  have hk := (eq_div_iff (mul_pos hx.1 (sub_pos.mpr hx.2)).ne').2 hb
  change m * betaKernel κ (A*κ+δ) x = _
  rw [hk,he, rightMeanBranchDensity,rightAtLevel_rightLevel hA hv]
  change m * ((Real.exp (κ*betaLogPotential A m) * Real.exp (-κ*rightLevel A v)) *
    (1-x)^δ / (x*(1-x))) = _
  rw [show m * ((Real.exp (κ*betaLogPotential A m) * Real.exp (-κ*rightLevel A v)) *
    (1-x)^δ / (x*(1-x))) = (m/(x*(1-x))) *
      ((Real.exp (κ*betaLogPotential A m) * Real.exp (-κ*rightLevel A v))*(1-x)^δ) by ring, hg]
  change _ = Real.exp (κ*betaLogPotential A m) *
      (((A+1)*v/((1+v)*(A-v))) * (Real.exp (-κ*rightLevel A v) * (1-x)^δ/v))
  field_simp [hv.1.ne', (add_pos zero_lt_one hv.1).ne', (sub_pos.mpr hv.2).ne']
  <;> ring

#print axioms branch_odds_identity
#print axioms left_mean_branch_jacobian
#print axioms right_mean_branch_jacobian
end
end BetaTails
