import MathProofs.WassersteinEulerMeshWeakError
import Mathlib.Analysis.SpecificLimits.Basic

/-! A uniform weak mesh estimate gives convergence of the equal-step
Euler expectations, including a zero-duration segment. -/
open MeasureTheory Set Filter Function
open scoped ENNReal ContDiff Topology
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {q : ℕ}
local notation "Y" => Coord q
local notation "P" => (ℝ×Y)

def equalEulerGrid (a b : ℝ) (n i : ℕ) : ℝ := a+(i:ℝ)*((b-a)/((n:ℝ)+1))

theorem equal_euler_grid_start (a b : ℝ) (n : ℕ) : equalEulerGrid a b n 0 = a := by
  simp [equalEulerGrid]

theorem equal_euler_grid_end (a b : ℝ) (n : ℕ) : equalEulerGrid a b n (n+1) = b := by
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  unfold equalEulerGrid
  push_cast
  field_simp

theorem equal_euler_grid_step (a b : ℝ) (n i : ℕ) :
    equalEulerGrid a b n (i+1)-equalEulerGrid a b n i = (b-a)/((n:ℝ)+1) := by
  unfold equalEulerGrid
  push_cast
  ring

theorem equal_euler_expectations_tendsto {a b : ℝ} (ab : a ≤ b) {C : ℝ}
    (μ : ℝ → Measure Y) (V : P → Y) (f : Y → ℝ)
    (est : ∀ n (t : ℕ → ℝ) (m : ℝ), t 0 = a → t n = b →
      (∀ i < n, t i ≤ t (i+1)) → (∀ i < n, t (i+1)-t i ≤ m) →
      |(∫ z, f z ∂μ b)-(∫ z, f (eulerMeshPoint V t z n) ∂μ a)| ≤ C*m*(b-a)) :
    Tendsto (fun n : ℕ ↦
      ∫ z, f (eulerMeshPoint V (equalEulerGrid a b n) z (n+1)) ∂μ a) atTop
      (𝓝 (∫ z, f z ∂μ b)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  let Δ (n : ℕ) := (b-a)/((n:ℝ)+1)
  have dh : Tendsto Δ atTop (𝓝 0) := by
    have g := (tendsto_const_div_atTop_nhds_zero_nat (b-a)).comp (tendsto_add_atTop_nat 1)
    simpa [Δ,Function.comp_def,Nat.cast_add] using g
  have up : Tendsto (fun n ↦ C*Δ n*(b-a)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (dh.const_mul C).mul_const (b-a)
  apply squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) up
  have H := est (n+1) (equalEulerGrid a b n) (Δ n) (equal_euler_grid_start a b n)
    (equal_euler_grid_end a b n)
    (fun i _ ↦ sub_nonneg.mp (by
      rw [equal_euler_grid_step]
      exact div_nonneg (sub_nonneg.mpr ab) (by positivity)))
    (fun i _ ↦ (equal_euler_grid_step a b n i).le)
  rw [Real.dist_eq]
  simpa only [abs_sub_comm] using H

#print axioms equal_euler_grid_start
#print axioms equal_euler_grid_end
#print axioms equal_euler_grid_step
#print axioms equal_euler_expectations_tendsto
end
end WassersteinHarmonicMapUniqueness
