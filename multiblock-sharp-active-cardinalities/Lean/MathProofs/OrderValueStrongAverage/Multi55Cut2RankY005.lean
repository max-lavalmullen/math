import MathProofs.OrderValueStrongAverage.Multi55Cut2RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_5:q 5=fastY A sizes β 5:=by
  change q 5=fastY A sizes (mixedBeta ext entries) 5
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 5]
  decide +kernel
#print axioms yq_5
theorem yq_6:q 6=fastY A sizes β 6:=by
  change q 6=fastY A sizes (mixedBeta ext entries) 6
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 6]
  decide +kernel
#print axioms yq_6
theorem yq_7:q 7=fastY A sizes β 7:=by
  change q 7=fastY A sizes (mixedBeta ext entries) 7
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 7]
  decide +kernel
#print axioms yq_7
theorem yq_8:q 8=fastY A sizes β 8:=by
  change q 8=fastY A sizes (mixedBeta ext entries) 8
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 8]
  decide +kernel
#print axioms yq_8
theorem yq_9:q 9=fastY A sizes β 9:=by
  change q 9=fastY A sizes (mixedBeta ext entries) 9
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 9]
  decide +kernel
#print axioms yq_9

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
