import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Normed.Module.Basic

/-! A discrete path has the same sharp displacement/action coefficient
as a continuous path: the sum of its time-step lengths. -/
open Finset
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem finite_euler_displacement_sq_le_action (S : Finset ι) (h : ι → ℝ)
    (hn : ∀ i ∈ S, 0 ≤ h i) (v : ι → H) :
    ‖∑ i ∈ S, h i • v i‖^2 ≤ (∑ i ∈ S, h i) * ∑ i ∈ S, h i * ‖v i‖^2 := by
  let a (i : ι) := Real.sqrt (h i)
  let b (i : ι) := a i*‖v i‖
  have ha (i) (hi : i ∈ S) : (a i)^2 = h i := Real.sq_sqrt (hn i hi)
  have e₁ : (∑ i ∈ S, a i*b i) = ∑ i ∈ S, h i*‖v i‖ := by
    apply sum_congr rfl
    intro i hi
    calc a i*b i = (a i)^2*‖v i‖ := by unfold b; ring
    _ = _ := by rw [ha i hi]
  have e₂ : (∑ i ∈ S, (a i)^2) = ∑ i ∈ S, h i := sum_congr rfl ha
  have e₃ : (∑ i ∈ S, (b i)^2) = ∑ i ∈ S, h i*‖v i‖^2 := by
    apply sum_congr rfl
    intro i hi
    rw [show (b i)^2 = (a i)^2 * ‖v i‖^2 from mul_pow _ _ _,ha i hi]
  have C := sum_mul_sq_le_sq_mul_sq S a b
  rw [e₁,e₂,e₃] at C
  have N : ‖∑ i ∈ S, h i • v i‖ ≤ ∑ i ∈ S, h i * ‖v i‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    exact sum_congr rfl fun i hi ↦ by rw [norm_smul,Real.norm_of_nonneg (hn i hi)]
  exact (pow_le_pow_left₀ (norm_nonneg _) N 2).trans C

#print axioms finite_euler_displacement_sq_le_action
end
end WassersteinHarmonicMapUniqueness
