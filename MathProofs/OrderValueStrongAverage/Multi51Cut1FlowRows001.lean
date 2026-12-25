import MathProofs.OrderValueStrongAverage.Multi51Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow4:∀ t:Fin 12,insideCheck ![1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow4
theorem insideRow5:∀ t:Fin 12,insideCheck ![1, 2, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow5
theorem insideRow6:∀ t:Fin 12,insideCheck ![2, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow6
theorem insideRow7:∀ t:Fin 12,insideCheck ![2, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow7

end
end Multi51Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
