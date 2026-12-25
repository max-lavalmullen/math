import MathProofs.OrderValueStrongAverage.CompactMass
import MathProofs.OrderValueStrongAverage.Multi55Cut4Data
namespace OrderValue
namespace HeterogeneousSure
namespace StrongAverage
namespace Multi55Cut4
open Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def masses:Fin 6→List ℚ:=![[(0:ℚ), (235164/17225:ℚ), (224717/43725:ℚ), (1989797/1486650:ℚ), (2113/13515:ℚ), (1046/67575:ℚ), (11/13515:ℚ), (8/473025:ℚ)], [(0:ℚ), (16891230997/17726454200:ℚ)], [(0:ℚ), (30089457731/31907617560:ℚ)], [(0:ℚ), (3041060744/3374844165:ℚ)], [(0:ℚ), (38669130854691/42971140787575:ℚ)], [(0:ℚ), (6437610230599264/1160220801264525:ℚ), (427639635593074/128913422362725:ℚ), (64437201054502/33149165750415:ℚ), (3042521593136/2729931297093:ℚ), (51664412168/82725190821:ℚ), (1796530642288/5249867879025:ℚ), (12551799250682/68248282427325:ℚ), (442956404122/4549885495155:ℚ), (99633063056/1949950926495:ℚ), (2476496876/84780475065:ℚ), (8434232806/505542832795:ℚ), (5357604884/583318653225:ℚ), (111331261/23332746129:ℚ), (17296760/7777582043:ℚ), (266104/338155741:ℚ)]]
def mass(j:Fin 6)(t:ℕ):ℚ:=(masses j).getD t 0
#print axioms sliceMass_eq

end
end Multi55Cut4
end StrongAverage
end HeterogeneousSure
end OrderValue
