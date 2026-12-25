import MathProofs.OrderValueStrongAverage.Multi55Cut2RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_40:q 40=fastY A sizes β 40:=by
  change q 40=fastY A sizes (mixedBeta ext entries) 40
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 40]
  decide +kernel
#print axioms yq_40
theorem yq_41:q 41=fastY A sizes β 41:=by
  change q 41=fastY A sizes (mixedBeta ext entries) 41
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 41]
  decide +kernel
#print axioms yq_41
theorem yq_42:q 42=fastY A sizes β 42:=by
  change q 42=fastY A sizes (mixedBeta ext entries) 42
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 42]
  decide +kernel
#print axioms yq_42
theorem yq_43:q 43=fastY A sizes β 43:=by
  change q 43=fastY A sizes (mixedBeta ext entries) 43
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 43]
  decide +kernel
#print axioms yq_43
theorem yq_44:q 44=fastY A sizes β 44:=by
  change q 44=fastY A sizes (mixedBeta ext entries) 44
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 44]
  decide +kernel
#print axioms yq_44

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
