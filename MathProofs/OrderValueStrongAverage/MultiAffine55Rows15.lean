import MathProofs.OrderValueStrongAverage.MultiAffine55Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine55
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_60:∀ j:Fin 39,check ![15, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_60
theorem row_61:∀ j:Fin 39,check ![15, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_61
theorem row_62:∀ j:Fin 39,check ![15, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_62
theorem row_63:∀ j:Fin 39,check ![15, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_63
end
end MultiAffine55
end StrongAverage
end HeterogeneousSure
end OrderValue
