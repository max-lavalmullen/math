import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Algebra for a tangential difference-quotient test in the flattened Dirichlet equation.
    The first estimate is pointwise, the second integrates it when the weak equation
    supplies exact cancellation. No Sobolev regularity is assumed or concluded here. -/
open MeasureTheory InnerProductSpace
open scoped InnerProductSpace
namespace MathProofs.WassersteinTangentialEnergyAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem graph_shear_quadratic_ellipticity {q a : E} {t L : ℝ}
    (hL : ‖q‖ ≤ L) :
    ‖a‖^2+t^2 ≤ (3+2*L^2)*(‖a-t • q‖^2+t^2) ∧
      ‖a-t • q‖^2+t^2 ≤ (3+2*L^2)*(‖a‖^2+t^2) := by
  have L0 : 0 ≤ L := (norm_nonneg _).trans hL
  have hs := norm_smul t q
  rw [Real.norm_eq_abs] at hs
  have hsq : ‖t • q‖^2 ≤ t^2*L^2 := by
    rw [hs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL 2) (sq_nonneg _)
  have H1 : ‖a‖ ≤ ‖a-t • q‖+‖t • q‖ := by
    simpa using norm_add_le (a-t • q) (t • q)
  have H2 : ‖a-t • q‖ ≤ ‖a‖+‖t • q‖ := norm_sub_le _ _
  have Q1 := pow_le_pow_left₀ (norm_nonneg _) H1 2
  have Q2 := pow_le_pow_left₀ (norm_nonneg _) H2 2
  have A := sq_nonneg (‖a-t • q‖-‖t • q‖)
  have B := sq_nonneg (‖a‖-‖t • q‖)
  constructor
  · nlinarith only [Q1,A,hsq,sq_nonneg ‖a-t • q‖,sq_nonneg t,
      mul_nonneg (sq_nonneg L) (sq_nonneg ‖a-t • q‖)]
  · nlinarith only [Q2,B,hsq,sq_nonneg ‖a‖,sq_nonneg t,
      mul_nonneg (sq_nonneg L) (sq_nonneg ‖a‖)]

theorem tangential_energy_pointwise {ell M K η v : ℝ} (hell : 0 < ell)
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (V U W AV BU : E)
    (elliptic : ell*‖V‖^2 ≤ ⟪AV,V⟫_ℝ) (aBound : ‖AV‖ ≤ M*‖V‖) (bBound : ‖BU‖ ≤ K*‖U‖) :
    ell/2*(η^2*‖V‖^2) ≤
      ⟪AV+BU,η^2 • V+(2*η*v) • W⟫_ℝ +
        (4*M^2/ell+1)*(v^2*‖W‖^2) + (K^2/ell+K^2)*(η^2*‖U‖^2) := by
  let a := |η| * ‖V‖
  let b := |v| * ‖W‖
  let c := |η| * ‖U‖
  have A2 : a^2 = η^2*‖V‖^2 := by simp [a,mul_pow,sq_abs]
  have B2 : b^2 = v^2*‖W‖^2 := by simp [b,mul_pow,sq_abs]
  have C2 : c^2 = η^2*‖U‖^2 := by simp [c,mul_pow,sq_abs]
  have t1 : 2*M*a*b ≤ ell/4*a^2+(4*M^2/ell)*b^2 := by
    apply (mul_le_mul_iff_of_pos_left hell).mp
    have H := sq_nonneg (ell*a/2-2*M*b)
    rw [show ell * (ell / 4 * a^2 + (4*M^2/ell)*b^2) =
        ell^2/4*a^2+4*M^2*b^2 by field_simp [hell.ne'] <;> ring]
    nlinarith only [H]
  have t2 : K*a*c ≤ ell/4*a^2+(K^2/ell)*c^2 := by
    apply (mul_le_mul_iff_of_pos_left hell).mp
    have H := sq_nonneg (ell*a/2-K*c)
    rw [show ell * (ell / 4 * a^2 + (K^2/ell)*c^2) =
        ell^2/4*a^2+K^2*c^2 by field_simp [hell.ne'] <;> ring]
    nlinarith only [H]
  have t3 : 2*K*b*c ≤ b^2+K^2*c^2 := by nlinarith only [sq_nonneg (b-K*c)]
  have I1 : |⟪AV,W⟫_ℝ| ≤ M*‖V‖*‖W‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right aBound (norm_nonneg _))
  have I2 : |⟪BU,V⟫_ℝ| ≤ K*‖U‖*‖V‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bBound (norm_nonneg _))
  have I3 : |⟪BU,W⟫_ℝ| ≤ K*‖U‖*‖W‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right bBound (norm_nonneg _))
  have N1 : -(2*M*a*b) ≤ (2*η*v)*⟪AV,W⟫_ℝ := by
    have H := mul_le_mul_of_nonneg_left I1 (abs_nonneg (2*η*v))
    have J := neg_le_abs ((2*η*v)*⟪AV,W⟫_ℝ)
    rw [abs_mul] at J
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H J
    dsimp [a,b]
    nlinarith only [H,J]
  have N2 : -(K*a*c) ≤ η^2*⟪BU,V⟫_ℝ := by
    have H := mul_le_mul_of_nonneg_left I2 (sq_nonneg η)
    have J := mul_le_mul_of_nonneg_left (neg_le_abs ⟪BU,V⟫_ℝ) (sq_nonneg η)
    dsimp [a,c]
    have e : |η| * |η| = η^2 := by rw [← pow_two,sq_abs]
    have P := congrArg (fun t : ℝ => (K*‖U‖*‖V‖)*t) e
    change (K*‖U‖*‖V‖)*(|η| * |η|) = (K*‖U‖*‖V‖)*η^2 at P
    nlinarith only [H,J,P]
  have N3 : -(2*K*b*c) ≤ (2*η*v)*⟪BU,W⟫_ℝ := by
    have H := mul_le_mul_of_nonneg_left I3 (abs_nonneg (2*η*v))
    have J := neg_le_abs ((2*η*v)*⟪BU,W⟫_ℝ)
    rw [abs_mul] at J
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H J
    dsimp [b,c]
    nlinarith only [H,J]
  have Q : ell*a^2 ≤ η^2*⟪AV,V⟫_ℝ := by
    rw [A2]
    nlinarith only [mul_le_mul_of_nonneg_left elliptic (sq_nonneg η)]
  rw [← A2,← B2,← C2,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [t1,t2,t3,N1,N2,N3,Q]

set_option maxHeartbeats 1400000 in
theorem tangential_energy_integral {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {ell M K : ℝ} (hell : 0 < ell) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (η v : Z → ℝ) (V U W AV BU : Z → E)
    (elliptic : ∀ᵐ x ∂μ, ell*‖V x‖^2 ≤ ⟪AV x,V x⟫_ℝ)
    (aBound : ∀ᵐ x ∂μ, ‖AV x‖ ≤ M*‖V x‖)
    (bBound : ∀ᵐ x ∂μ, ‖BU x‖ ≤ K*‖U x‖)
    (aI : Integrable (fun x => (η x)^2*‖V x‖^2) μ)
    (bI : Integrable (fun x => (v x)^2*‖W x‖^2) μ)
    (cI : Integrable (fun x => (η x)^2*‖U x‖^2) μ)
    (zeroI : Integrable (fun x => ⟪AV x+BU x,(η x)^2 • V x+(2*η x*v x) • W x⟫_ℝ) μ)
    (cancel : (∫ x, ⟪AV x+BU x,(η x)^2 • V x+(2*η x*v x) • W x⟫_ℝ ∂μ) = 0) :
    ell/2*(∫ x, (η x)^2*‖V x‖^2 ∂μ) ≤
      (4*M^2/ell+1)*(∫ x, (v x)^2*‖W x‖^2 ∂μ) + (K^2/ell+K^2)*(∫ x, (η x)^2*‖U x‖^2 ∂μ) := by
  have HB := bI.const_mul (4*M^2/ell+1)
  have HC := cI.const_mul (K^2/ell+K^2)
  have H := integral_mono_ae (aI.const_mul (ell/2)) ((zeroI.add HB).add HC) (by
    filter_upwards [elliptic,aBound,bBound] with x e a b
    exact tangential_energy_pointwise hell hM hK (V x) (U x) (W x) (AV x) (BU x) e a b)
  simp only [integral_const_mul] at H
  rw [integral_add' (zeroI.add HB) HC,integral_add' zeroI HB,cancel,zero_add,
      integral_const_mul,integral_const_mul] at H
  exact H

#print axioms graph_shear_quadratic_ellipticity
#print axioms tangential_energy_pointwise
#print axioms tangential_energy_integral
end MathProofs.WassersteinTangentialEnergyAlgebra
