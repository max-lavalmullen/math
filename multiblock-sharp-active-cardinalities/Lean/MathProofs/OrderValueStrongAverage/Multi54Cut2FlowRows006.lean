import MathProofs.OrderValueStrongAverage.Multi54Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi54Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow24:∀ t:Fin 14,insideCheck ![3, 0, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow24
theorem insideRow25:∀ t:Fin 14,insideCheck ![3, 0, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow25
theorem insideRow26:∀ t:Fin 14,insideCheck ![3, 0, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow26
theorem insideRow27:∀ t:Fin 14,insideCheck ![3, 0, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow27

end
end Multi54Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
