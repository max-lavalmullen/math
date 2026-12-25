import MathProofs.OrderValueStrongAverage.MultiAffine54Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace MultiAffine54
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem row_88:∀ j:Fin 38,check ![11, 0, 0, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_88
theorem row_89:∀ j:Fin 38,check ![11, 0, 0, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_89
theorem row_90:∀ j:Fin 38,check ![11, 0, 1, 0, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_90
theorem row_91:∀ j:Fin 38,check ![11, 0, 1, 1, j.val]:=by
  intro j
  fin_cases j <;> decide +kernel
#print axioms row_91
end
end MultiAffine54
end StrongAverage
end HeterogeneousSure
end OrderValue
