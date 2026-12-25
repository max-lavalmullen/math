import MathProofs.OrderValueStrongAverage.Multi55Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow96:∀ t:Fin 16,insideCheck ![6, 0, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow96
theorem insideRow97:∀ t:Fin 16,insideCheck ![6, 0, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow97
theorem insideRow98:∀ t:Fin 16,insideCheck ![6, 0, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow98
theorem insideRow99:∀ t:Fin 16,insideCheck ![6, 0, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow99

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
