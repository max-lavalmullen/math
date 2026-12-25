import MathProofs.OrderValueStrongAverage.MultiAffine50Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine50
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_28:∀ j:Fin 36,check ![9, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_28
theorem row_29:∀ j:Fin 36,check ![9, 2, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_29
theorem row_30:∀ j:Fin 36,check ![10, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_30
theorem row_31:∀ j:Fin 36,check ![10, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_31
end
end MultiAffine50
end StrongAverage
end HeterogeneousSure
end OrderValue
