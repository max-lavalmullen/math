import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P212
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨6,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨311836045274750576610929374800969777348,311836045274750576610929374800969777349⟩,⟨705684970456760554870533175174594606137,733750214531488106765516818906681886103⟩,⟨689469496102473524886764847684944177716,689781332147748275463375777059745147497⟩,⟨579013640155331421318149457228223032911,579275518780458210744344911528190569345⟩⟩
def K : DyadicBox := ⟨5770845731592622081704956528652503909637,5784354218885769500938636868661018835650⟩
def mask : ℕ := 1267650600228229399297675755519
def R : DyadicBox := ⟨-105316559075498868919428075285642043,-96242116206364317844696965833270237⟩
def obs : Array DyadicBox := #[⟨-5658003601528731321667210042646129304,-4811164986479833001499398992169057765⟩,⟨-14291055641935243617504813513956335907,-13310803434505614455964586793128459316⟩,⟨-5438663848658310693969582851867622524,-5107902976898402078049378236846192124⟩,⟨-1988466894087685092883291413999914306,-1789605466637366059164041827264863094⟩,⟨-446275876324526536197444343627927462,-405708084505429135264888834440239264⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P212



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P213
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨6,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨337793927937950126364603966659678626340,337793927937950126364603966659678626341⟩,⟨764427658923581135963098776550852731406,794829112437996647335913133550223807781⟩,⟨746862374670807729392139370284549442837,747200168598745679518503974251209121467⟩,⟨735978908056502361847420896580263228628,736311779566252023702620996488259729422⟩⟩
def K : DyadicBox := ⟨8238191765351870229158628966211505826088,8260135726704880237705243845562435015432⟩
def mask : ℕ := 1267650600228228697809260380159
def R : DyadicBox := ⟨-129688708684660461719062125378201868,-115413008767635642133782509190930888⟩
def obs : Array DyadicBox := #[⟨-6408866866097255759603832107693071197,-5199275564611184500710618596393178343⟩,⟨-19212553543489937509291682672512613792,-17499799231937561412640022513365041185⟩,⟨-6367964687227543885695333796900638590,-5779432615319173124511736966296312938⟩,⟨-1753373938735560020108934037386413561,-1549052694147349158364596577157307183⟩,⟨-518326797575656462091703507292317613,-462179823941961061267700282750317270⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P213



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P214
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨7,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨310705109768526251735133115669712156065,310705109768526251735133115669712156066⟩,⟨703125663406174907676606240760558609174,731089123285342270332768221170832703224⟩,⟨686968997698211542586379318745733577059,687279702807980068838114451861403289219⟩,⟨572736734990311098335091665514079918107,572995774671446471966179450075596914916⟩⟩
def K : DyadicBox := ⟨5685714141438359527979245737430242947075,5698946719121694699860157598875588152167⟩
def mask : ℕ := 1267650600228229399297675755519
def R : DyadicBox := ⟨-78527301891045841178422791157687600,-71838017408954676007762187256304314⟩
def obs : Array DyadicBox := #[⟨-5614887947664931602778096797756853701,-4782538652843824164571647958314388517⟩,⟨-14103437206231735943189674777587718630,-13148374068873566136245024481538334794⟩,⟨-5412302314061609073373275933385147839,-5088053607224020771875872656542122649⟩,⟨-1993653702689700106663655330489246134,-1796351581245098593969219777091191077⟩,⟨-441446893529037495573839448458402918,-402245980043888026767491741644302020⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P214



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P215
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨10,by decide⟩,⟨7,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨338924863444174451240400225790936247623,338924863444174451240400225790936247624⟩,⟨766986965974166783157025710964888728369,797490203684142483768661731286072990660⟩,⟨749362873075069711692524899223760043494,749701797938513886143765299449550979745⟩,⟨743395866267038019087682038529084696206,743732092348569922307531736420775824530⟩⟩
def K : DyadicBox := ⟨8372362985990851046257914081608063289589,8394787041973890431061103921361614318100⟩
def mask : ℕ := 1267650600228226446009446694911
def R : DyadicBox := ⟨-98527000628214619556158325221053733,-87470380880323309954522755968755398⟩
def obs : Array DyadicBox := #[⟨-6429110096607127812471073622895450131,-5203078723279074442457123855205801274⟩,⟨-19453572408392753948138246617268621090,-17699349004577573336314982018268857144⟩,⟨-6442277377273466061701676015549783429,-5805207789317791566781653148724450146⟩,⟨-1739280985018840747927206686051848445,-1536129503715723832028413669360144818⟩,⟨-522055120117169195513464238068196527,-461285005690702789391106304796767208⟩]
def chunk (j : Fin 5) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem aff : fixedAffineDataW43 A B (middleCurvTimeBoxW48 p) = T := by decide +kernel
theorem coeff : middleCurvCoeffW48 B W p = some K := by decide +kernel

theorem chunk00 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 0 =
      some (chunk 0) := by decide +kernel

theorem chunk01 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 1 =
      some (chunk 1) := by decide +kernel

theorem chunk02 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 2 =
      some (chunk 2) := by decide +kernel

theorem chunk03 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 3 =
      some (chunk 3) := by decide +kernel

theorem chunk04 :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) 4 =
      some (chunk 4) := by decide +kernel

theorem chunks (j : Fin 5) :
    middleCurvHybridChunkW48 B W K T MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) j =
      some (chunk j) := by
  fin_cases j
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04

theorem cert :
    middleCurvHybridRowW48 B W K (fixedAffineDataW43 A B (middleCurvTimeBoxW48 p))
      MiddleObsCacheN5W40.table (middleCurvChooseW48 mask) p = some R := by
  rw [aff,middleCurvHybridRow_from_chunks_w48 _ _ _ _ _ _ _ _ chunks]
  decide +kernel
#print axioms cert
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P215
