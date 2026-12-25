import MathProofs.OrderValueStrongAverage.Multi55Cut2RankDefs
import MathProofs.OrderValueStrongAverage.CompactMassSix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut2
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mass_0_3:mass 0 3=sliceMass ext entries 0 3:=by
  change mass 0 3=sliceMass massExt6 entries 0 3
  rw [sliceMass_six entries 0 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
#print axioms mass_0_3

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
