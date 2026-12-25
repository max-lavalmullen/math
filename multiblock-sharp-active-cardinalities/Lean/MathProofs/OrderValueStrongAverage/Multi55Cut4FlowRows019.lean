import MathProofs.OrderValueStrongAverage.Multi55Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow76:∀ t:Fin 16,insideCheck ![4, 1, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow76
theorem insideRow77:∀ t:Fin 16,insideCheck ![4, 1, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow77
theorem insideRow78:∀ t:Fin 16,insideCheck ![4, 1, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow78
theorem insideRow79:∀ t:Fin 16,insideCheck ![4, 1, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow79

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
