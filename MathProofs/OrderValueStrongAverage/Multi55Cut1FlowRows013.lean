import MathProofs.OrderValueStrongAverage.Multi55Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow52:∀ t:Fin 16,insideCheck ![3, 0, 1, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow52
theorem insideRow53:∀ t:Fin 16,insideCheck ![3, 0, 1, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow53
theorem insideRow54:∀ t:Fin 16,insideCheck ![3, 0, 1, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow54
theorem insideRow55:∀ t:Fin 16,insideCheck ![3, 0, 1, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow55

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
