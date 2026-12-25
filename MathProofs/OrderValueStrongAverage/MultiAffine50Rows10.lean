import MathProofs.OrderValueStrongAverage.MultiAffine50Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine50
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_40:∀ j:Fin 36,check ![13, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_40
theorem row_41:∀ j:Fin 36,check ![13, 2, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_41
end
end MultiAffine50
end StrongAverage
end HeterogeneousSure
end OrderValue
