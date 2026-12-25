import MathProofs.OrderValueStrongAverage.MultiAffine51Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine51
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_28:∀ j:Fin 37,check ![14, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_28
theorem row_29:∀ j:Fin 37,check ![14, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_29
end
end MultiAffine51
end StrongAverage
end HeterogeneousSure
end OrderValue
