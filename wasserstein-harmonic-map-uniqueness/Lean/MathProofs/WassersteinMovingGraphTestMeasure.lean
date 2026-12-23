import MathProofs.WassersteinReverseHolderWeakLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Projected test measures of approximating graphs: a fixed finite
base measure and pointwise convergence of graph maps suffice. No
surface Jacobian convergence is assumed. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace WassersteinHarmonicMapUniqueness
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y]

set_option maxHeartbeats 1150000 in
theorem moving_graph_integral_square_tendsto {ν : Measure X} [IsFiniteMeasure ν]
    {F : X → Y} {Fj : ℕ → X → Y} (Fm : Measurable F)
    (Fjm : ∀ j, Measurable (Fj j))
    (h : ∀ᵐ x ∂ν, Tendsto (fun j ↦ Fj j x) atTop (𝓝 (F x)))
    (f : BoundedContinuousFunction Y ℝ) :
    Tendsto (fun j ↦ ∫ y, (f y)^2 ∂ν.map (Fj j)) atTop
      (𝓝 (∫ y, (f y)^2 ∂ν.map F)) := by
  let a (j : ℕ) (x : X) := (f (Fj j x))^2
  let b (x : X) := (f (F x))^2
  have ff : Measurable (fun y ↦ (f y)^2) := f.continuous.measurable.pow_const 2
  have Me (j : ℕ) : AEStronglyMeasurable (a j) ν := (ff.comp (Fjm j)).aestronglyMeasurable
  have H (j : ℕ) : ∀ᵐ x ∂ν, ‖a j x‖ ≤ ‖f‖^2 := ae_of_all _ fun x ↦ by
    change ‖(f (Fj j x))^2‖ ≤ ‖f‖^2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) _
  have L : ∀ᵐ x ∂ν, Tendsto (fun j ↦ a j x) atTop (𝓝 (b x)) := by
    filter_upwards [h] with x hx
    exact ((f.continuous.pow 2).continuousAt.tendsto.comp hx)
  have A := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖^2)
    (Eventually.of_forall Me) (Eventually.of_forall H) (integrable_const _) L
  rw [integral_map Fm.aemeasurable ff.aestronglyMeasurable]
  refine A.congr' (Eventually.of_forall fun j ↦ ?_)
  exact (integral_map (Fjm j).aemeasurable ff.aestronglyMeasurable).symm

#print axioms moving_graph_integral_square_tendsto
end
end WassersteinHarmonicMapUniqueness
