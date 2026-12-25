import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow68:∀ t:Fin 16,insideCheck ![4, 0, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow68
theorem insideRow69:∀ t:Fin 16,insideCheck ![4, 0, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow69
theorem insideRow70:∀ t:Fin 16,insideCheck ![4, 0, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow70
theorem insideRow71:∀ t:Fin 16,insideCheck ![4, 0, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow71

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
