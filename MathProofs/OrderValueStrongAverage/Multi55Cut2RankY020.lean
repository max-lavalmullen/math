import MathProofs.OrderValueStrongAverage.Multi55Cut2RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_20:q 20=fastY A sizes β 20:=by
  change q 20=fastY A sizes (mixedBeta ext entries) 20
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 20]
  decide +kernel
#print axioms yq_20
theorem yq_21:q 21=fastY A sizes β 21:=by
  change q 21=fastY A sizes (mixedBeta ext entries) 21
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 21]
  decide +kernel
#print axioms yq_21
theorem yq_22:q 22=fastY A sizes β 22:=by
  change q 22=fastY A sizes (mixedBeta ext entries) 22
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 22]
  decide +kernel
#print axioms yq_22
theorem yq_23:q 23=fastY A sizes β 23:=by
  change q 23=fastY A sizes (mixedBeta ext entries) 23
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 23]
  decide +kernel
#print axioms yq_23
theorem yq_24:q 24=fastY A sizes β 24:=by
  change q 24=fastY A sizes (mixedBeta ext entries) 24
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 24]
  decide +kernel
#print axioms yq_24

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
