import MathProofs.OrderValueStrongAverage.Multi55Cut4RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_10:q 10=fastY A sizes β 10:=by
  change q 10=fastY A sizes (mixedBeta ext entries) 10
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 10]
  decide +kernel
#print axioms yq_10
theorem yq_11:q 11=fastY A sizes β 11:=by
  change q 11=fastY A sizes (mixedBeta ext entries) 11
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 11]
  decide +kernel
#print axioms yq_11
theorem yq_12:q 12=fastY A sizes β 12:=by
  change q 12=fastY A sizes (mixedBeta ext entries) 12
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 12]
  decide +kernel
#print axioms yq_12
theorem yq_13:q 13=fastY A sizes β 13:=by
  change q 13=fastY A sizes (mixedBeta ext entries) 13
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 13]
  decide +kernel
#print axioms yq_13
theorem yq_14:q 14=fastY A sizes β 14:=by
  change q 14=fastY A sizes (mixedBeta ext entries) 14
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 14]
  decide +kernel
#print axioms yq_14

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
