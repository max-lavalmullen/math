import MathProofs.OrderValueStrongAverage.MultiAffine54Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_116:∀ j:Fin 38,check ![14, 1, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_116
theorem row_117:∀ j:Fin 38,check ![14, 1, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_117
theorem row_118:∀ j:Fin 38,check ![14, 1, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_118
theorem row_119:∀ j:Fin 38,check ![14, 1, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_119
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
