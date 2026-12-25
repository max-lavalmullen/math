import MathProofs.OrderValueStrongAverage.Multi55Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow0:∀ t:Fin 16,insideCheck ![0, 0, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow0
theorem insideRow1:∀ t:Fin 16,insideCheck ![0, 0, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow1
theorem insideRow2:∀ t:Fin 16,insideCheck ![0, 0, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow2
theorem insideRow3:∀ t:Fin 16,insideCheck ![0, 0, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow3

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
