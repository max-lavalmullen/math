import MathProofs.OrderValueStrongAverage.MultiAffine52Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine52
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_48:∀ j:Fin 37,check ![12, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_48
theorem row_49:∀ j:Fin 37,check ![12, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_49
theorem row_50:∀ j:Fin 37,check ![12, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_50
theorem row_51:∀ j:Fin 37,check ![12, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_51
end
end MultiAffine52
end StrongAverage
end HeterogeneousSure
end OrderValue
