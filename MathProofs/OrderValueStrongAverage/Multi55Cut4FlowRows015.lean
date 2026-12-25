import MathProofs.OrderValueStrongAverage.Multi55Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow60:∀ t:Fin 16,insideCheck ![3, 1, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow60
theorem insideRow61:∀ t:Fin 16,insideCheck ![3, 1, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow61
theorem insideRow62:∀ t:Fin 16,insideCheck ![3, 1, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow62
theorem insideRow63:∀ t:Fin 16,insideCheck ![3, 1, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow63

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
