import MathProofs.OrderValueStrongAverage.Multi52Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow32:∀ t:Fin 12,insideCheck ![4, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow32
theorem insideRow33:∀ t:Fin 12,insideCheck ![4, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow33
theorem insideRow34:∀ t:Fin 12,insideCheck ![4, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow34
theorem insideRow35:∀ t:Fin 12,insideCheck ![4, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow35

end
end Multi52Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
