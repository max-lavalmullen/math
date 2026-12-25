import MathProofs.OrderValueStrongAverage.MultiAffine52Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine52
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_32:∀ j:Fin 37,check ![8, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_32
theorem row_33:∀ j:Fin 37,check ![8, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_33
theorem row_34:∀ j:Fin 37,check ![8, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_34
theorem row_35:∀ j:Fin 37,check ![8, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_35
end
end MultiAffine52
end StrongAverage
end HeterogeneousSure
end OrderValue
