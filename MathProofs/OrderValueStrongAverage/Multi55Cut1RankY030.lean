import MathProofs.OrderValueStrongAverage.Multi55Cut1RankMass
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem yq_30:q 30=fastY A sizes β 30:=by
  change q 30=fastY A sizes (mixedBeta ext entries) 30
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 30]
  decide +kernel
#print axioms yq_30
theorem yq_31:q 31=fastY A sizes β 31:=by
  change q 31=fastY A sizes (mixedBeta ext entries) 31
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 31]
  decide +kernel
#print axioms yq_31
theorem yq_32:q 32=fastY A sizes β 32:=by
  change q 32=fastY A sizes (mixedBeta ext entries) 32
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 32]
  decide +kernel
#print axioms yq_32
theorem yq_33:q 33=fastY A sizes β 33:=by
  change q 33=fastY A sizes (mixedBeta ext entries) 33
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 33]
  decide +kernel
#print axioms yq_33
theorem yq_34:q 34=fastY A sizes β 34:=by
  change q 34=fastY A sizes (mixedBeta ext entries) 34
  rw [←aggregateY_eq A sizes ext (by decide +kernel) entries mass mass_ok 34]
  decide +kernel
#print axioms yq_34

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
