import MathProofs.OrderValueStrongAverage.Multi51Cut5Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut5
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow56:∀ t:Fin 12,insideCheck ![7, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow56
theorem insideRow57:∀ t:Fin 12,insideCheck ![7, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow57
theorem insideRow58:∀ t:Fin 12,insideCheck ![7, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow58
theorem insideRow59:∀ t:Fin 12,insideCheck ![7, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow59

end
end Multi51Cut5
end StrongAverage
end HeterogeneousSure
end OrderValue
