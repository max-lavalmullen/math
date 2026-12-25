import MathProofs.OrderValueStrongAverage.Multi53Cut3Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi53Cut3
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow24:∀ t:Fin 12,insideCheck ![6, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow24
theorem insideRow25:∀ t:Fin 12,insideCheck ![6, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow25
theorem insideRow26:∀ t:Fin 12,insideCheck ![6, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow26
theorem insideRow27:∀ t:Fin 12,insideCheck ![6, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow27

end
end Multi53Cut3
end StrongAverage
end HeterogeneousSure
end OrderValue
