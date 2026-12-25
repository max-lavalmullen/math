import MathProofs.OrderValueStrongAverage.Multi51Cut5Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut5
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow48:∀ t:Fin 12,insideCheck ![6, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow48
theorem insideRow49:∀ t:Fin 12,insideCheck ![6, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow49
theorem insideRow50:∀ t:Fin 12,insideCheck ![6, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow50
theorem insideRow51:∀ t:Fin 12,insideCheck ![6, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow51

end
end Multi51Cut5
end StrongAverage
end HeterogeneousSure
end OrderValue
