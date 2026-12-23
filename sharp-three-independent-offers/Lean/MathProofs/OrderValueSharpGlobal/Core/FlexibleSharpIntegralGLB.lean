import MathProofs.OrderValueSharpGlobal.Core.FlexibleSharpConditional
import MathProofs.OrderValueSharpGlobal.Core.MixedSharpIntegralGLB
namespace SharpIntervals
open OrderValue OrderValueDyadic MeasureTheory
noncomputable section

theorem integral_order_ratio_glb_of_mixed_cover_flexible (root : FlexibleCoverBox unit) :
    IsGLB integralOrderRatios optRetain := by
  rw [integral_ratios_eq_finite]
  exact finite_order_ratio_glb_of_mixed_cover_flexible root

theorem integral_order_infimum_not_attained_flexible (root : FlexibleCoverBox unit) :
    optRetain ∉ integralOrderRatios := by
  rw [integral_ratios_eq_finite]
  exact finite_order_infimum_not_attained_flexible root

#print axioms integral_order_ratio_glb_of_mixed_cover_flexible
#print axioms integral_order_infimum_not_attained_flexible
end
end SharpIntervals
