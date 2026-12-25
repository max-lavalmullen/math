import MathProofs.OrderValueStrongAverage.Multi50Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi50Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow8:∀ t:Fin 11,insideCheck ![2, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow8
theorem insideRow9:∀ t:Fin 11,insideCheck ![2, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow9
theorem insideRow10:∀ t:Fin 11,insideCheck ![2, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow10
theorem insideRow11:∀ t:Fin 11,insideCheck ![2, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow11

end
end Multi50Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
