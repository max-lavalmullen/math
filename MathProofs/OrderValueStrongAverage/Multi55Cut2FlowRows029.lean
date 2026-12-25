import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow116:∀ t:Fin 16,insideCheck ![7, 0, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow116
theorem insideRow117:∀ t:Fin 16,insideCheck ![7, 0, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow117
theorem insideRow118:∀ t:Fin 16,insideCheck ![7, 0, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow118
theorem insideRow119:∀ t:Fin 16,insideCheck ![7, 0, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow119

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
