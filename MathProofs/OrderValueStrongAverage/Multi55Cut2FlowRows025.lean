import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow100:∀ t:Fin 16,insideCheck ![6, 0, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow100
theorem insideRow101:∀ t:Fin 16,insideCheck ![6, 0, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow101
theorem insideRow102:∀ t:Fin 16,insideCheck ![6, 0, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow102
theorem insideRow103:∀ t:Fin 16,insideCheck ![6, 0, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow103

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
