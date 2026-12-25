import MathProofs.OrderValueStrongAverage.MultiAffine52Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine52
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_44:∀ j:Fin 37,check ![11, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_44
theorem row_45:∀ j:Fin 37,check ![11, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_45
theorem row_46:∀ j:Fin 37,check ![11, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_46
theorem row_47:∀ j:Fin 37,check ![11, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_47
end
end MultiAffine52
end StrongAverage
end HeterogeneousSure
end OrderValue
