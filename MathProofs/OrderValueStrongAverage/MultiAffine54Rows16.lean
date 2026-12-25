import MathProofs.OrderValueStrongAverage.MultiAffine54Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_64:∀ j:Fin 38,check ![8, 0, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_64
theorem row_65:∀ j:Fin 38,check ![8, 0, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_65
theorem row_66:∀ j:Fin 38,check ![8, 0, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_66
theorem row_67:∀ j:Fin 38,check ![8, 0, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_67
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
