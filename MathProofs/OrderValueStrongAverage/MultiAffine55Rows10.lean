import MathProofs.OrderValueStrongAverage.MultiAffine55Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine55
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_40:∀ j:Fin 39,check ![10, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_40
theorem row_41:∀ j:Fin 39,check ![10, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_41
theorem row_42:∀ j:Fin 39,check ![10, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_42
theorem row_43:∀ j:Fin 39,check ![10, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_43
end
end MultiAffine55
end StrongAverage
end HeterogeneousSure
end OrderValue
