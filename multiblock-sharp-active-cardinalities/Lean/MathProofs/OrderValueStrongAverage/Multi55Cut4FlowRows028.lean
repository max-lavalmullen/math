import MathProofs.OrderValueStrongAverage.Multi55Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow112:∀ t:Fin 16,insideCheck ![7, 0, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow112
theorem insideRow113:∀ t:Fin 16,insideCheck ![7, 0, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow113
theorem insideRow114:∀ t:Fin 16,insideCheck ![7, 0, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow114
theorem insideRow115:∀ t:Fin 16,insideCheck ![7, 0, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow115

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
