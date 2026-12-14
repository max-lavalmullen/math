import MathProofs.WassersteinSmoothBoundaryTestApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Dual estimates against smooth compact tests extend to any bounded
continuous test after a fixed smooth compact localization. The
localization does not require approximating a discontinuous cap
indicator. -/
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {d : ℕ}
local notation "E" => SourceEuclidean d

set_option maxHeartbeats 1700000 in
theorem localized_smooth_dual_to_bounded_continuous (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {χ : E → ℝ}
    (χs : ContDiff ℝ ∞ χ) (χc : HasCompactSupport χ) {A : ℝ}
    (dual : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ tsupport χ →
      (∫ x, f x ∂μ) ≤ A*Real.sqrt (∫ x, (f x)^2 ∂ν)) :
    ∀ f : BoundedContinuousFunction E ℝ,
      (∫ x, χ x*f x ∂μ) ≤ A*Real.sqrt (∫ x, (χ x*f x)^2 ∂ν) := by
  intro f
  obtain ⟨R,sub⟩ := χc.isCompact.isBounded.subset_closedBall (0:E)
  let r : ℝ := max R 1
  have rp : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have rR : R ≤ r := le_max_left _ _
  let ε (n : ℕ) : ℝ := 1/(n+1)
  have ep (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have eb (n : ℕ) : ε n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have et : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ap (n : ℕ) := continuous_smooth_approx_in_nested_balls f.continuous 0 rp
    (show r < r+1 by linarith) (ep n)
  choose g gs gc gsub err using ap
  let u (n : ℕ) (x : E) := χ x*g n x
  have usc (n : ℕ) : ContDiff ℝ ∞ (u n) := χs.mul (gs n)
  have ucc (n : ℕ) : HasCompactSupport (u n) := χc.mul_right
  have usub (n : ℕ) : tsupport (u n) ⊆ tsupport χ := tsupport_mul_subset_left
  obtain ⟨B,hB⟩ := χc.exists_bound_of_continuous χs.continuous
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let C := B*(‖f‖+1)
  have bound (n : ℕ) (x : E) : ‖u n x‖ ≤ C := by
    by_cases hx : x ∈ tsupport χ
    · have H := err n x (closedBall_subset_closedBall rR (sub hx))
      have q : ‖g n x‖ ≤ ‖f‖+1 := calc
        _ = ‖g n x-f x+f x‖ := by congr 1; ring
        _ ≤ ‖g n x-f x‖+‖f x‖ := norm_add_le _ _
        _ ≤ ‖f‖+1 := by
          rw [Real.norm_eq_abs]
          linarith only [H,eb n,f.norm_coe_le_norm x]
      exact (norm_mul_le _ _).trans (mul_le_mul (hB x) q (norm_nonneg _) B0)
    · simp [u,image_eq_zero_of_notMem_tsupport hx,show 0 ≤ C by dsimp [C]; positivity]
  have pt (x : E) : Tendsto (fun n => u n x) atTop (𝓝 (χ x*f x)) := by
    by_cases hx : x ∈ tsupport χ
    · have v : Tendsto (fun n => g n x-f x) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => by
          rw [Real.norm_eq_abs]
          exact err n x (closedBall_subset_closedBall rR (sub hx))) et
      have l := v.add_const (f x)
      simp only [sub_add_cancel,zero_add] at l
      exact l.const_mul (χ x)
    · simp [u,image_eq_zero_of_notMem_tsupport hx,tendsto_const_nhds]
  have I : Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, χ x*f x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun n => (usc n).continuous.aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall (bound n)
    · exact integrable_const C
    · exact Eventually.of_forall pt
  have J : Tendsto (fun n => ∫ x, (u n x)^2 ∂ν) atTop (𝓝 (∫ x, (χ x*f x)^2 ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C^2)
    · exact Eventually.of_forall fun n => ((usc n).continuous.pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (bound n x) 2
    · exact integrable_const (C^2)
    · exact Eventually.of_forall fun x => (pt x).pow 2
  exact le_of_tendsto_of_tendsto I ((Real.continuous_sqrt.continuousAt.tendsto.comp J).const_mul A)
    (Eventually.of_forall fun n => dual (u n) (usc n) (ucc n) (usub n))

#print axioms localized_smooth_dual_to_bounded_continuous
end
end WassersteinHarmonicMapUniqueness
