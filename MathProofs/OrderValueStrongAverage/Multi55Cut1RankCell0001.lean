import MathProofs.OrderValueStrongAverage.Multi55Cut1RankDefs
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mass_0_1:mass 0 1=sliceMass ext entries 0 1:=by decide +kernel
#print axioms mass_0_1

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
