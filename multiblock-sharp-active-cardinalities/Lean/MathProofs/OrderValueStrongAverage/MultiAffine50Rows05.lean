import MathProofs.OrderValueStrongAverage.MultiAffine50Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine50
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_20:∀ j:Fin 36,check ![6, 2, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_20
theorem row_21:∀ j:Fin 36,check ![7, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_21
theorem row_22:∀ j:Fin 36,check ![7, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_22
theorem row_23:∀ j:Fin 36,check ![7, 2, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_23
end
end MultiAffine50
end StrongAverage
end HeterogeneousSure
end OrderValue
