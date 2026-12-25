import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow92:∀ t:Fin 16,insideCheck ![5, 1, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow92
theorem insideRow93:∀ t:Fin 16,insideCheck ![5, 1, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow93
theorem insideRow94:∀ t:Fin 16,insideCheck ![5, 1, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow94
theorem insideRow95:∀ t:Fin 16,insideCheck ![5, 1, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow95

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
