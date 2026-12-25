import MathProofs.OrderValueStrongAverage.Multi52Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow28:∀ t:Fin 12,insideCheck ![3, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow28
theorem insideRow29:∀ t:Fin 12,insideCheck ![3, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow29
theorem insideRow30:∀ t:Fin 12,insideCheck ![3, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow30
theorem insideRow31:∀ t:Fin 12,insideCheck ![3, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow31

end
end Multi52Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
