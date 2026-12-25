import MathProofs.OrderValueStrongAverage.Multi55Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow120:∀ t:Fin 16,insideCheck ![7, 1, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow120
theorem insideRow121:∀ t:Fin 16,insideCheck ![7, 1, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow121
theorem insideRow122:∀ t:Fin 16,insideCheck ![7, 1, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow122
theorem insideRow123:∀ t:Fin 16,insideCheck ![7, 1, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow123

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
