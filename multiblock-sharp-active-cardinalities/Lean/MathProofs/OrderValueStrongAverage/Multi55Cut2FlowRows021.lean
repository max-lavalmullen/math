import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow84:∀ t:Fin 16,insideCheck ![5, 0, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow84
theorem insideRow85:∀ t:Fin 16,insideCheck ![5, 0, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow85
theorem insideRow86:∀ t:Fin 16,insideCheck ![5, 0, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow86
theorem insideRow87:∀ t:Fin 16,insideCheck ![5, 0, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow87

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
