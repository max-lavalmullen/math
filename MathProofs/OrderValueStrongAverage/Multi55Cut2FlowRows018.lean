import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow72:∀ t:Fin 16,insideCheck ![4, 1, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow72
theorem insideRow73:∀ t:Fin 16,insideCheck ![4, 1, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow73
theorem insideRow74:∀ t:Fin 16,insideCheck ![4, 1, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow74
theorem insideRow75:∀ t:Fin 16,insideCheck ![4, 1, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow75

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
