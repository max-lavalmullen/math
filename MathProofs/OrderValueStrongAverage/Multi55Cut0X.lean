import MathProofs.OrderValueStrongAverage.Multi55Cut0Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut0
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem outside_flow:∀ k∈fastGrid sizes,k∉compactGrid ext→choice k=true:=by
  exact outside_choice_prefix sizes ext rangeExt thresholds 4 (by decide +kernel) (by decide +kernel)
theorem xp:∀ j,p j=fastX 55 sizes choice j:=by
  intro j
  rw [←compactXNeg_eq A sizes ext sz dj cover ane (by decide +kernel) choice outside_flow j]
  fin_cases j <;> decide +kernel
#print axioms outside_flow
#print axioms xp

end
end Multi55Cut0
end StrongAverage
end HeterogeneousSure
end OrderValue
