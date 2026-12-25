import MathProofs.OrderValueStrongAverage.Multi54Cut0Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi54Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow48:∀ t:Fin 13,insideCheck ![6, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow48
theorem insideRow49:∀ t:Fin 13,insideCheck ![6, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow49
theorem insideRow50:∀ t:Fin 13,insideCheck ![6, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow50
theorem insideRow51:∀ t:Fin 13,insideCheck ![6, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow51

end
end Multi54Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
