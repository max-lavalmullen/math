import MathProofs.OrderValueStrongAverage.Multi52Cut2Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi52Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem insideRow12:∀ t:Fin 12,insideCheck ![2, 0, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow12
theorem insideRow13:∀ t:Fin 12,insideCheck ![2, 0, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow13
theorem insideRow14:∀ t:Fin 12,insideCheck ![2, 1, 0, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow14
theorem insideRow15:∀ t:Fin 12,insideCheck ![2, 1, 1, t.val]:=by
  intro t
  fin_cases t <;> decide +kernel
#print axioms insideRow15

end
end Multi52Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
