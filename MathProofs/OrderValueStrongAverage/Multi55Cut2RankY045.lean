import MathProofs.OrderValueStrongAverage.Multi55Cut2RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_45:q 45=fastY A sizes β 45:=by
  change q 45=fastY A sizes (mixedBeta ext entries) 45
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 45]
  decide +kernel
#print axioms yq_45
theorem yq_46:q 46=fastY A sizes β 46:=by
  change q 46=fastY A sizes (mixedBeta ext entries) 46
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 46]
  decide +kernel
#print axioms yq_46
theorem yq_47:q 47=fastY A sizes β 47:=by
  change q 47=fastY A sizes (mixedBeta ext entries) 47
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 47]
  decide +kernel
#print axioms yq_47
theorem yq_48:q 48=fastY A sizes β 48:=by
  change q 48=fastY A sizes (mixedBeta ext entries) 48
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 48]
  decide +kernel
#print axioms yq_48
theorem yq_49:q 49=fastY A sizes β 49:=by
  change q 49=fastY A sizes (mixedBeta ext entries) 49
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 49]
  decide +kernel
#print axioms yq_49

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
