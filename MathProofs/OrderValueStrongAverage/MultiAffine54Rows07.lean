import MathProofs.OrderValueStrongAverage.MultiAffine54Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_28:∀ j:Fin 38,check ![3, 1, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_28
theorem row_29:∀ j:Fin 38,check ![3, 1, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_29
theorem row_30:∀ j:Fin 38,check ![3, 1, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_30
theorem row_31:∀ j:Fin 38,check ![3, 1, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_31
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
