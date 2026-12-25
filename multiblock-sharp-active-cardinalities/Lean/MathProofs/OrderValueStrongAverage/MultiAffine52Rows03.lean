import MathProofs.OrderValueStrongAverage.MultiAffine52Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine52
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_12:∀ j:Fin 37,check ![3, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_12
theorem row_13:∀ j:Fin 37,check ![3, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_13
theorem row_14:∀ j:Fin 37,check ![3, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_14
theorem row_15:∀ j:Fin 37,check ![3, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_15
end
end MultiAffine52
end StrongAverage
end HeterogeneousSure
end OrderValue
