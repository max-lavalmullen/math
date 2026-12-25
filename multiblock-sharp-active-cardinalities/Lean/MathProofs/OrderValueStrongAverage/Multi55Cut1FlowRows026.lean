import MathProofs.OrderValueStrongAverage.Multi55Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow104:∀ t:Fin 16,insideCheck ![6, 1, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow104
theorem insideRow105:∀ t:Fin 16,insideCheck ![6, 1, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow105
theorem insideRow106:∀ t:Fin 16,insideCheck ![6, 1, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow106
theorem insideRow107:∀ t:Fin 16,insideCheck ![6, 1, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow107

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
