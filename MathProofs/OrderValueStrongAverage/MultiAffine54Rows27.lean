import MathProofs.OrderValueStrongAverage.MultiAffine54Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_108:∀ j:Fin 38,check ![13, 1, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_108
theorem row_109:∀ j:Fin 38,check ![13, 1, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_109
theorem row_110:∀ j:Fin 38,check ![13, 1, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_110
theorem row_111:∀ j:Fin 38,check ![13, 1, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_111
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
