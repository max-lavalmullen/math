import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow124:∀ t:Fin 16,insideCheck ![7, 1, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow124
theorem insideRow125:∀ t:Fin 16,insideCheck ![7, 1, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow125
theorem insideRow126:∀ t:Fin 16,insideCheck ![7, 1, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow126
theorem insideRow127:∀ t:Fin 16,insideCheck ![7, 1, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow127

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
