import MathProofs.OrderValueStrongAverage.Multi51Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow8:∀ t:Fin 12,insideCheck ![2, 2, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow8
theorem insideRow9:∀ t:Fin 12,insideCheck ![3, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow9
theorem insideRow10:∀ t:Fin 12,insideCheck ![3, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow10
theorem insideRow11:∀ t:Fin 12,insideCheck ![3, 2, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow11

end
end Multi51Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
