import MathProofs.OrderValueStrongAverage.Multi54Cut5Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi54Cut5
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow36:∀ t:Fin 13,insideCheck ![4, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow36
theorem insideRow37:∀ t:Fin 13,insideCheck ![4, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow37
theorem insideRow38:∀ t:Fin 13,insideCheck ![4, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow38
theorem insideRow39:∀ t:Fin 13,insideCheck ![4, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow39

end
end Multi54Cut5
end StrongAverage
end HeterogeneousSure
end OrderValue
