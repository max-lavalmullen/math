import MathProofs.OrderValueStrongAverage.Multi55Cut1RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_15:q 15=fastY A sizes β 15:=by
  change q 15=fastY A sizes (mixedBeta ext entries) 15
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 15]
  decide +kernel
#print axioms yq_15
theorem yq_16:q 16=fastY A sizes β 16:=by
  change q 16=fastY A sizes (mixedBeta ext entries) 16
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 16]
  decide +kernel
#print axioms yq_16
theorem yq_17:q 17=fastY A sizes β 17:=by
  change q 17=fastY A sizes (mixedBeta ext entries) 17
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 17]
  decide +kernel
#print axioms yq_17
theorem yq_18:q 18=fastY A sizes β 18:=by
  change q 18=fastY A sizes (mixedBeta ext entries) 18
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 18]
  decide +kernel
#print axioms yq_18
theorem yq_19:q 19=fastY A sizes β 19:=by
  change q 19=fastY A sizes (mixedBeta ext entries) 19
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 19]
  decide +kernel
#print axioms yq_19

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
