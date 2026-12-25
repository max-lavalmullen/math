import MathProofs.OrderValueStrongAverage.MultiAffine51Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine51
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_24:∀ j:Fin 37,check ![12, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_24
theorem row_25:∀ j:Fin 37,check ![12, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_25
theorem row_26:∀ j:Fin 37,check ![13, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_26
theorem row_27:∀ j:Fin 37,check ![13, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_27
end
end MultiAffine51
end StrongAverage
end HeterogeneousSure
end OrderValue
