import MathProofs.OrderValueStrongAverage.Multi55Cut1RankDefs
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem mass_0_2:mass 0 2=sliceMass ext entries 0 2:=by decide +kernel
#print axioms mass_0_2

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
