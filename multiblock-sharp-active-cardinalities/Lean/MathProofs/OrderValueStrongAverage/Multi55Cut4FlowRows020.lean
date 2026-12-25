import MathProofs.OrderValueStrongAverage.Multi55Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow80:∀ t:Fin 16,insideCheck ![5, 0, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow80
theorem insideRow81:∀ t:Fin 16,insideCheck ![5, 0, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow81
theorem insideRow82:∀ t:Fin 16,insideCheck ![5, 0, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow82
theorem insideRow83:∀ t:Fin 16,insideCheck ![5, 0, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow83

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
