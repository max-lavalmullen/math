import MathProofs.OrderValueStrongAverage.Multi52Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow20:∀ t:Fin 12,insideCheck ![3, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow20
theorem insideRow21:∀ t:Fin 12,insideCheck ![3, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow21
theorem insideRow22:∀ t:Fin 12,insideCheck ![3, 2, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow22
theorem insideRow23:∀ t:Fin 12,insideCheck ![3, 2, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow23

end
end Multi52Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
