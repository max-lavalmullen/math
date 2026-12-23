import MathProofs.OrderValueLimit

namespace OrderValue
open MeasureTheory Filter
noncomputable section

/-- Replacing null-set negative values by zero does not alter the stopping
stage. This lets pointwise-nonnegative optimization results apply to
almost surely nonnegative integrable random variables. -/
theorem integralStage_nonneg_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (hy : ∀ᵐ x ∂P, 0≤Y x) :
    integralStage P (fun x => max (Y x) 0) = integralStage P Y := by
  funext t
  unfold integralStage
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  rw [max_eq_left hx]

#print axioms integralStage_nonneg_version
end
end OrderValue
