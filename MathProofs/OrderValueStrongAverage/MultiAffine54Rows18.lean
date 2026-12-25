import MathProofs.OrderValueStrongAverage.MultiAffine54Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_72:∀ j:Fin 38,check ![9, 0, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_72
theorem row_73:∀ j:Fin 38,check ![9, 0, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_73
theorem row_74:∀ j:Fin 38,check ![9, 0, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_74
theorem row_75:∀ j:Fin 38,check ![9, 0, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_75
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
