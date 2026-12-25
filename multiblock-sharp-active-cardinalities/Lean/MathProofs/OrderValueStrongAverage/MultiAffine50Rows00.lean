import MathProofs.OrderValueStrongAverage.MultiAffine50Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine50
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_0:∀ j:Fin 36,check ![0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_0
theorem row_1:∀ j:Fin 36,check ![0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_1
theorem row_2:∀ j:Fin 36,check ![0, 2, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_2
theorem row_3:∀ j:Fin 36,check ![1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_3
end
end MultiAffine50
end StrongAverage
end HeterogeneousSure
end OrderValue
