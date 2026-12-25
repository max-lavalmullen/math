import MathProofs.OrderValueStrongAverage.Multi55Cut2RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_35:q 35=fastY A sizes β 35:=by
  change q 35=fastY A sizes (mixedBeta ext entries) 35
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 35]
  decide +kernel
#print axioms yq_35
theorem yq_36:q 36=fastY A sizes β 36:=by
  change q 36=fastY A sizes (mixedBeta ext entries) 36
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 36]
  decide +kernel
#print axioms yq_36
theorem yq_37:q 37=fastY A sizes β 37:=by
  change q 37=fastY A sizes (mixedBeta ext entries) 37
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 37]
  decide +kernel
#print axioms yq_37
theorem yq_38:q 38=fastY A sizes β 38:=by
  change q 38=fastY A sizes (mixedBeta ext entries) 38
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 38]
  decide +kernel
#print axioms yq_38
theorem yq_39:q 39=fastY A sizes β 39:=by
  change q 39=fastY A sizes (mixedBeta ext entries) 39
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 39]
  decide +kernel
#print axioms yq_39

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
