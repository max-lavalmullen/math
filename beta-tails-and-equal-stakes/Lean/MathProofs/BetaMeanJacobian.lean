import MathProofs.BetaLevelSubstitution
import MathProofs.BetaKernelDefinition

/-! Exact log-potential and Jacobian equalities for the shifted mean proof. -/
namespace BetaTails
open MeasureTheory Set

noncomputable section

def referenceMean (A : ℝ) : ℝ := 1/(A+1)

def betaLogPotential (A x : ℝ) : ℝ := Real.log x + A*Real.log (1-x)

theorem referenceMean_mem {A : ℝ} (hA : 0 < A) : referenceMean A ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨by unfold referenceMean; positivity, ?_⟩
  exact (div_lt_iff₀ (by linarith : 0 < A+1)).2 (by linarith)

theorem referenceMean_eq_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    referenceMean (b/a) = mean a b := by
  unfold referenceMean mean
  have hab := add_pos ha hb
  field_simp [ha.ne',hab.ne',show b+a ≠ 0 by linarith]
  <;> ring

theorem left_potential_identity {A u : ℝ} (hA : 0 < A) (hu : u ∈ Ioo (0 : ℝ) 1) :
    betaLogPotential A (referenceMean A*(1-u)) =
      betaLogPotential A (referenceMean A) - leftLevel A u := by
  have hm := referenceMean_mem hA
  have h₁ : 1 - referenceMean A*(1-u) = (1-referenceMean A)*(1+u/A) := by
    unfold referenceMean
    field_simp [hA.ne',show A+1 ≠ 0 by linarith]
    <;> ring
  have hp : 0 < 1+u/A := add_pos zero_lt_one (div_pos hu.1 hA)
  rw [betaLogPotential, h₁, Real.log_mul hm.1.ne' (sub_pos.mpr hu.2).ne',
    Real.log_mul (sub_pos.mpr hm.2).ne' hp.ne']
  unfold betaLogPotential leftLevel
  ring

theorem right_potential_identity {A v : ℝ} (hA : 0 < A) (hv : v ∈ Ioo (0 : ℝ) A) :
    betaLogPotential A (referenceMean A*(1+v)) =
      betaLogPotential A (referenceMean A) - rightLevel A v := by
  have hm := referenceMean_mem hA
  have h₁ : 1 - referenceMean A*(1+v) = (1-referenceMean A)*(1-v/A) := by
    unfold referenceMean
    field_simp [hA.ne',show A+1 ≠ 0 by linarith]
    <;> ring
  have hp : 0 < 1-v/A := sub_pos.mpr ((div_lt_iff₀ hA).2 (by simpa using hv.2))
  rw [betaLogPotential, h₁, Real.log_mul hm.1.ne' (add_pos zero_lt_one hv.1).ne',
    Real.log_mul (sub_pos.mpr hm.2).ne' hp.ne']
  unfold betaLogPotential rightLevel
  ring

theorem left_affine_coordinate_mem {A u : ℝ} (hA : 0 < A) (hu : u ∈ Ioo (0 : ℝ) 1) :
    referenceMean A*(1-u) ∈ Ioo (0 : ℝ) 1 := by
  have hm := referenceMean_mem hA
  exact ⟨mul_pos hm.1 (sub_pos.mpr hu.2),
    (mul_lt_of_lt_one_right hm.1 (by linarith [hu.1])).trans hm.2⟩

theorem right_affine_coordinate_mem {A v : ℝ} (hA : 0 < A) (hv : v ∈ Ioo (0 : ℝ) A) :
    referenceMean A*(1+v) ∈ Ioo (0 : ℝ) 1 := by
  have hm := referenceMean_mem hA
  refine ⟨mul_pos hm.1 (add_pos zero_lt_one hv.1),?_⟩
  unfold referenceMean
  rw [one_div_mul_eq_div]
  exact (div_lt_one (by linarith : 0 < A+1)).2 (by linarith [hv.2])

theorem betaKernel_factor_potential {A κ δ x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaKernel κ (A*κ+δ) x * (x*(1-x)) =
      Real.exp (κ*betaLogPotential A x) * (1-x)^δ := by
  have hy : 0 < 1-x := sub_pos.mpr hx.2
  unfold betaKernel betaLogPotential
  have hx' : x^(κ-1) * x = x^κ := by
    calc
      _ = x^(κ-1)*x^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx.1]; congr 1; ring
  have hy' : (1-x)^(A*κ+δ-1) * (1-x) = (1-x)^(A*κ+δ) := by
    calc
      _ = (1-x)^(A*κ+δ-1)*(1-x)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hy]; congr 1; ring
  calc
    _ = (x^(κ-1)*x)*((1-x)^(A*κ+δ-1)*(1-x)) := by ring
    _ = x^κ * ((1-x)^(A*κ) * (1-x)^δ) := by rw [hx',hy',Real.rpow_add hy]
    _ = _ := by
      rw [Real.rpow_def_of_pos hx.1,Real.rpow_def_of_pos hy]
      rw [← mul_assoc,← Real.exp_add]
      congr 2
      ring

#print axioms referenceMean_eq_mean
#print axioms left_potential_identity
#print axioms right_potential_identity
#print axioms betaKernel_factor_potential
end
end BetaTails
