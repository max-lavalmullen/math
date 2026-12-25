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
theorem mass_2_0:mass 2 0=sliceMass ext entries 2 0:=by decide +kernel
#print axioms mass_2_0
theorem mass_2_1:mass 2 1=sliceMass ext entries 2 1:=by
  change mass 2 1=sliceMass massExt6 entries 2 1
  rw [sliceMass_six entries 2 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
#print axioms mass_2_1

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
