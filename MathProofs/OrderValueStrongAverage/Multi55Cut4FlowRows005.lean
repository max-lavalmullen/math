import MathProofs.OrderValueStrongAverage.Multi55Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow20:∀ t:Fin 16,insideCheck ![1, 0, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow20
theorem insideRow21:∀ t:Fin 16,insideCheck ![1, 0, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow21
theorem insideRow22:∀ t:Fin 16,insideCheck ![1, 0, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow22
theorem insideRow23:∀ t:Fin 16,insideCheck ![1, 0, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow23

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
