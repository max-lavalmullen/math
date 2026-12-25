import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi55Cut1Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut1
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 6→List ℚ:=![[(0:ℚ), (131287274/9663225:ℚ), (1256993/247775:ℚ), (957991/743325:ℚ), (2113/13515:ℚ), (1046/67575:ℚ), (11/13515:ℚ), (8/473025:ℚ)], [(0:ℚ), (248408383/270570300:ℚ)], [(0:ℚ), (30089457731/31907617560:ℚ)], [(0:ℚ), (23993351089/26998753320:ℚ)], [(0:ℚ), (231166257997061/257826844725450:ℚ)], [(0:ℚ), (51330902837480027/9281766410116200:ℚ), (852746427450263/257826844725450:ℚ), (514063422383801/265193326003320:ℚ), (5515256644763/4963511449260:ℚ), (51464218229/82725190821:ℚ), (3318110604112/9749754632475:ℚ), (12458709069047/68248282427325:ℚ), (438952525342/4549885495155:ℚ), (691625817161/13649656485465:ℚ), (2476496876/84780475065:ℚ), (8434232806/505542832795:ℚ), (5357604884/583318653225:ℚ), (111331261/23332746129:ℚ), (17296760/7777582043:ℚ), (266104/338155741:ℚ)]]
def mass(j:Fin 6)(t:ℕ):ℚ:=(masses j).getD t 0
#print axioms sliceMass_eq

end
end Multi55Cut1
end StrongAverage
end HeterogeneousSure
end OrderValue
