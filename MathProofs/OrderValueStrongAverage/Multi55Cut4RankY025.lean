import MathProofs.OrderValueStrongAverage.Multi55Cut4RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_25:q 25=fastY A sizes β 25:=by
  change q 25=fastY A sizes (mixedBeta ext entries) 25
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 25]
  decide +kernel
#print axioms yq_25
theorem yq_26:q 26=fastY A sizes β 26:=by
  change q 26=fastY A sizes (mixedBeta ext entries) 26
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 26]
  decide +kernel
#print axioms yq_26
theorem yq_27:q 27=fastY A sizes β 27:=by
  change q 27=fastY A sizes (mixedBeta ext entries) 27
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 27]
  decide +kernel
#print axioms yq_27
theorem yq_28:q 28=fastY A sizes β 28:=by
  change q 28=fastY A sizes (mixedBeta ext entries) 28
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 28]
  decide +kernel
#print axioms yq_28
theorem yq_29:q 29=fastY A sizes β 29:=by
  change q 29=fastY A sizes (mixedBeta ext entries) 29
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 29]
  decide +kernel
#print axioms yq_29

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
