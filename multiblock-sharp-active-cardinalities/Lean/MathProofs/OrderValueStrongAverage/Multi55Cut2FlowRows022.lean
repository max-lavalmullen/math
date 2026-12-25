import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow88:∀ t:Fin 16,insideCheck ![5, 1, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow88
theorem insideRow89:∀ t:Fin 16,insideCheck ![5, 1, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow89
theorem insideRow90:∀ t:Fin 16,insideCheck ![5, 1, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow90
theorem insideRow91:∀ t:Fin 16,insideCheck ![5, 1, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow91

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
