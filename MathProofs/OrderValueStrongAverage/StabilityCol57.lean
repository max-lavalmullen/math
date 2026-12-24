import MathProofs.OrderValueStrongAverage.StabilityMatrix
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def col57:List (Fin 88×ℤ):=[(23,(446626220040)), (24,(446626220040)), (25,(893252440080)), (84,(-208241169)), (85,(-193881529)), (86,(-209353609)), (87,(2126791524))]
def colDen57:ℕ:=446626220040
theorem colValid57:colValid col57 colDen57 57:=by
  apply colValid_of_all _ _ _ (by decide)
  decide +kernel

end
end StrongAverage
end HeterogeneousSure
end OrderValue
