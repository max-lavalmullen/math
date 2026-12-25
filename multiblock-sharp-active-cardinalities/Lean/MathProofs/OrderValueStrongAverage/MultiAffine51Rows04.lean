import MathProofs.OrderValueStrongAverage.MultiAffine51Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine51
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_16:∀ j:Fin 37,check ![8, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_16
theorem row_17:∀ j:Fin 37,check ![8, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_17
theorem row_18:∀ j:Fin 37,check ![9, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_18
theorem row_19:∀ j:Fin 37,check ![9, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_19
end
end MultiAffine51
end StrongAverage
end HeterogeneousSure
end OrderValue
