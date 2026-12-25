import MathProofs.OrderValueStrongAverage.MultiAffine54Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_96:∀ j:Fin 38,check ![12, 0, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_96
theorem row_97:∀ j:Fin 38,check ![12, 0, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_97
theorem row_98:∀ j:Fin 38,check ![12, 0, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_98
theorem row_99:∀ j:Fin 38,check ![12, 0, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_99
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
