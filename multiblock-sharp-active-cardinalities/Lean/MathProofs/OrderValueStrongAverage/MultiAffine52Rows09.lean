import MathProofs.OrderValueStrongAverage.MultiAffine52Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine52
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_36:∀ j:Fin 37,check ![9, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_36
theorem row_37:∀ j:Fin 37,check ![9, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_37
theorem row_38:∀ j:Fin 37,check ![9, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_38
theorem row_39:∀ j:Fin 37,check ![9, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_39
end
end MultiAffine52
end StrongAverage
end HeterogeneousSure
end OrderValue
