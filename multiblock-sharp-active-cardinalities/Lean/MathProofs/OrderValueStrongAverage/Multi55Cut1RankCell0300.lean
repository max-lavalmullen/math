import MathProofs.OrderValueStrongAverage.Multi55Cut1RankDefs
import MathProofs.OrderValueStrongAverage.CompactMassSix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mass_3_0:mass 3 0=sliceMass ext entries 3 0:=by decide +kernel
#print axioms mass_3_0
theorem mass_3_1:mass 3 1=sliceMass ext entries 3 1:=by
  change mass 3 1=sliceMass massExt6 entries 3 1
  rw [sliceMass_six entries 3 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
#print axioms mass_3_1

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
