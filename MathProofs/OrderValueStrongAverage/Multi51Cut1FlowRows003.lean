import MathProofs.OrderValueStrongAverage.Multi51Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi51Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow12:∀ t:Fin 12,insideCheck ![4, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow12
theorem insideRow13:∀ t:Fin 12,insideCheck ![4, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow13
theorem insideRow14:∀ t:Fin 12,insideCheck ![4, 2, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow14
theorem insideRow15:∀ t:Fin 12,insideCheck ![5, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow15

end
end Multi51Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
