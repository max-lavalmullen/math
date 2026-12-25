import MathProofs.OrderValueStrongAverage.MultiAffine50Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine50
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_4:∀ j:Fin 36,check ![1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_4
theorem row_5:∀ j:Fin 36,check ![1, 2, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_5
theorem row_6:∀ j:Fin 36,check ![2, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_6
theorem row_7:∀ j:Fin 36,check ![2, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_7
end
end MultiAffine50
end StrongAverage
end HeterogeneousSure
end OrderValue
