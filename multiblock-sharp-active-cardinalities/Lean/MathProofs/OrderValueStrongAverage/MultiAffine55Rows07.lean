import MathProofs.OrderValueStrongAverage.MultiAffine55Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine55
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_28:∀ j:Fin 39,check ![7, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_28
theorem row_29:∀ j:Fin 39,check ![7, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_29
theorem row_30:∀ j:Fin 39,check ![7, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_30
theorem row_31:∀ j:Fin 39,check ![7, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_31
end
end MultiAffine55
end StrongAverage
end HeterogeneousSure
end OrderValue
