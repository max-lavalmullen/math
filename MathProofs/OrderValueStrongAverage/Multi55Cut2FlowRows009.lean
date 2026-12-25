import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow36:∀ t:Fin 16,insideCheck ![2, 0, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow36
theorem insideRow37:∀ t:Fin 16,insideCheck ![2, 0, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow37
theorem insideRow38:∀ t:Fin 16,insideCheck ![2, 0, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow38
theorem insideRow39:∀ t:Fin 16,insideCheck ![2, 0, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow39

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
