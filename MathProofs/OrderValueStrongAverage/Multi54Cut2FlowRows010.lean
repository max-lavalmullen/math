import MathProofs.OrderValueStrongAverage.Multi54Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi54Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow40:∀ t:Fin 14,insideCheck ![5, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow40
theorem insideRow41:∀ t:Fin 14,insideCheck ![5, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow41
theorem insideRow42:∀ t:Fin 14,insideCheck ![5, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow42
theorem insideRow43:∀ t:Fin 14,insideCheck ![5, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow43

end
end Multi54Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
