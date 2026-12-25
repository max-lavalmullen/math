import MathProofs.OrderValueStrongAverage.Multi55Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow64:∀ t:Fin 16,insideCheck ![4, 0, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow64
theorem insideRow65:∀ t:Fin 16,insideCheck ![4, 0, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow65
theorem insideRow66:∀ t:Fin 16,insideCheck ![4, 0, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow66
theorem insideRow67:∀ t:Fin 16,insideCheck ![4, 0, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow67

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
