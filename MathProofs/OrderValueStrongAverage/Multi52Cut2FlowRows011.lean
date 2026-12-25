import MathProofs.OrderValueStrongAverage.Multi52Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow44:∀ t:Fin 12,insideCheck ![7, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow44
theorem insideRow45:∀ t:Fin 12,insideCheck ![7, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow45
theorem insideRow46:∀ t:Fin 12,insideCheck ![7, 2, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow46
theorem insideRow47:∀ t:Fin 12,insideCheck ![7, 2, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow47

end
end Multi52Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
