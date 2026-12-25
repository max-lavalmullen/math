import MathProofs.OrderValueStrongAverage.Multi55Cut2RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_50:q 50=fastY A sizes β 50:=by
  change q 50=fastY A sizes (mixedBeta ext entries) 50
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 50]
  decide +kernel
#print axioms yq_50
theorem yq_51:q 51=fastY A sizes β 51:=by
  change q 51=fastY A sizes (mixedBeta ext entries) 51
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 51]
  decide +kernel
#print axioms yq_51
theorem yq_52:q 52=fastY A sizes β 52:=by
  change q 52=fastY A sizes (mixedBeta ext entries) 52
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 52]
  decide +kernel
#print axioms yq_52
theorem yq_53:q 53=fastY A sizes β 53:=by
  change q 53=fastY A sizes (mixedBeta ext entries) 53
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 53]
  decide +kernel
#print axioms yq_53
theorem yq_54:q 54=fastY A sizes β 54:=by
  change q 54=fastY A sizes (mixedBeta ext entries) 54
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 54]
  decide +kernel
#print axioms yq_54

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
