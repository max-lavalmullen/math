import MathProofs.OrderValueStrongAverage.Multi52Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow16:∀ t:Fin 12,insideCheck ![2, 2, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow16
theorem insideRow17:∀ t:Fin 12,insideCheck ![2, 2, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow17
theorem insideRow18:∀ t:Fin 12,insideCheck ![3, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow18
theorem insideRow19:∀ t:Fin 12,insideCheck ![3, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow19

end
end Multi52Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
