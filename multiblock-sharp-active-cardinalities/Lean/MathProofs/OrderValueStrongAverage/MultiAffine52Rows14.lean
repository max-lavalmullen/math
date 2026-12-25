import MathProofs.OrderValueStrongAverage.MultiAffine52Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine52
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_56:∀ j:Fin 37,check ![14, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_56
theorem row_57:∀ j:Fin 37,check ![14, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_57
theorem row_58:∀ j:Fin 37,check ![14, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_58
theorem row_59:∀ j:Fin 37,check ![14, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_59
end
end MultiAffine52
end StrongAverage
end HeterogeneousSure
end OrderValue
