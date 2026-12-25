import MathProofs.OrderValueStrongAverage.Multi52Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow52:∀ t:Fin 12,insideCheck ![6, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow52
theorem insideRow53:∀ t:Fin 12,insideCheck ![6, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow53
theorem insideRow54:∀ t:Fin 12,insideCheck ![6, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow54
theorem insideRow55:∀ t:Fin 12,insideCheck ![6, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow55

end
end Multi52Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
