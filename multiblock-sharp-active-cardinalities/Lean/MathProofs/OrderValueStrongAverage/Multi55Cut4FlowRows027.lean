import MathProofs.OrderValueStrongAverage.Multi55Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow108:∀ t:Fin 16,insideCheck ![6, 1, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow108
theorem insideRow109:∀ t:Fin 16,insideCheck ![6, 1, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow109
theorem insideRow110:∀ t:Fin 16,insideCheck ![6, 1, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow110
theorem insideRow111:∀ t:Fin 16,insideCheck ![6, 1, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow111

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
