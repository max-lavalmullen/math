import MathProofs.OrderValueStrongAverage.Multi55Cut4RankDefs
import MathProofs.OrderValueStrongAverage.CompactMassSix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mass_4_0:mass 4 0=sliceMass ext entries 4 0:=by decide +kernel
#print axioms mass_4_0
theorem mass_4_1:mass 4 1=sliceMass ext entries 4 1:=by
  change mass 4 1=sliceMass massExt6 entries 4 1
  rw [sliceMass_six entries 4 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
#print axioms mass_4_1

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
