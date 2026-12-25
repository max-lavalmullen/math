import MathProofs.OrderValueStrongAverage.Multi54Cut0Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi54Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow44:∀ t:Fin 13,insideCheck ![5, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow44
theorem insideRow45:∀ t:Fin 13,insideCheck ![5, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow45
theorem insideRow46:∀ t:Fin 13,insideCheck ![5, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow46
theorem insideRow47:∀ t:Fin 13,insideCheck ![5, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow47

end
end Multi54Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
