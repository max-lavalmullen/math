import MathProofs.OrderValueStrongAverage.MultiAffine52Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine52
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_8:∀ j:Fin 37,check ![2, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_8
theorem row_9:∀ j:Fin 37,check ![2, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_9
theorem row_10:∀ j:Fin 37,check ![2, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_10
theorem row_11:∀ j:Fin 37,check ![2, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_11
end
end MultiAffine52
end StrongAverage
end HeterogeneousSure
end OrderValue
