import MathProofs.OrderValueStrongAverage.Multi55Cut1RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_0:q 0=fastY A sizes β 0:=by
  change q 0=fastY A sizes (mixedBeta ext entries) 0
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 0]
  decide +kernel
#print axioms yq_0
theorem yq_1:q 1=fastY A sizes β 1:=by
  change q 1=fastY A sizes (mixedBeta ext entries) 1
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 1]
  decide +kernel
#print axioms yq_1
theorem yq_2:q 2=fastY A sizes β 2:=by
  change q 2=fastY A sizes (mixedBeta ext entries) 2
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 2]
  decide +kernel
#print axioms yq_2
theorem yq_3:q 3=fastY A sizes β 3:=by
  change q 3=fastY A sizes (mixedBeta ext entries) 3
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 3]
  decide +kernel
#print axioms yq_3
theorem yq_4:q 4=fastY A sizes β 4:=by
  change q 4=fastY A sizes (mixedBeta ext entries) 4
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 4]
  decide +kernel
#print axioms yq_4

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
