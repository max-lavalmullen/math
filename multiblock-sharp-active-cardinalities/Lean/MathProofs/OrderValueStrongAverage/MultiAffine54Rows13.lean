import MathProofs.OrderValueStrongAverage.MultiAffine54Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_52:∀ j:Fin 38,check ![6, 1, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_52
theorem row_53:∀ j:Fin 38,check ![6, 1, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_53
theorem row_54:∀ j:Fin 38,check ![6, 1, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_54
theorem row_55:∀ j:Fin 38,check ![6, 1, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_55
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
