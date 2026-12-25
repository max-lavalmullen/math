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
theorem mass_0_0:mass 0 0=sliceMass ext entries 0 0:=by decide +kernel
#print axioms mass_0_0

end
end Multi55Cut2
end StrongAverage
end HeterogeneousSure
end OrderValue
