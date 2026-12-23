import MathProofs.OrderValueSharpGlobal.Core.BlendDyadic
import MathProofs.OrderValueSharpGlobal.Core.SimpleBridge
import MathProofs.OrderValueSharpGlobal.Core.LocalIntervalZeroAlt
import MathProofs.OrderValueSharpGlobal.Core.SquareMargin
namespace SharpIntervals
open OrderValue
set_option maxHeartbeats 10000000
theorem blendExact_eq_simplified (a b k p w y z d : ℝ) :
    blendExact a b k p w y z d = simplifiedExpr a b k p w y z d := by
  simp only [blendExact,simplifiedExpr,div_eq_mul_inv,sub_eq_add_neg]
  ring_nf

#print axioms blendExact_eq_simplified
end SharpIntervals
