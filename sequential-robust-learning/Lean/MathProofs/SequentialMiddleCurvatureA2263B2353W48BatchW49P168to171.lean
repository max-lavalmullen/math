import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P168
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨253107381167707293076055738110796891068,253107381167707293076055738110796891069⟩,⟨572782003582521604231114135344733364486,595561667887615260607959151774705084686⟩,⟨559620419761800824991159236962971926151,559873527142968532284235292701082723045⟩,⟨309616633059604364030646407202987810163,309756667719513728283939327332885136182⟩⟩
def K : DyadicBox := ⟨2864674864704979845402109478385251345016,2869561609802647304143275156425984184457⟩
def mask : ℕ := 1267650600228229401496658116607
def R : DyadicBox := ⟨-90347381441832699737852054470935800,-84132380999905981551675324125576208⟩
def obs : Array DyadicBox := #[⟨-3054640376788409219313102243369217957,-2735578205733350971261207651471549836⟩,⟨-7483842864631618693071680633883980223,-6915536272367055624954320185028873611⟩,⟨-4474528536967939099585688239237612163,-4290686443115660584332483243002495494⟩,⟨-1609034812004829946926866926951436997,-1528752923649376364913450938940786216⟩,⟨-194656845324963301175823660769385323,-189327803471288518131049461228911849⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P168



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P169
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨272783549528288514094614109738299435727,272783549528288514094614109738299435728⟩,⟨617309172582516907396111730337771623049,641859692040062873664627000214218572269⟩,⟨603124428007045904663191796631380052392,603397211556574193177286410741118351831⟩,⟨387582697763339208728519998413947186893,387757995229537010270233485523134860890⟩⟩
def K : DyadicBox := ⟨3563991408158668391783662250138065187284,3570776700909944304572984084010475213810⟩
def mask : ℕ := 1267650600227845468941254131711
def R : DyadicBox := ⟨-108331379110939395761425264303413753,-100100987134997945675865402371996149⟩
def obs : Array DyadicBox := #[⟨-3933177753172193522749577892779416597,-3487088475590871985940574550955536007⟩,⟨-9197451707111712730223915796350478319,-8612967743348265470082792470321135367⟩,⟨-4891581195117125324236757510928667822,-4525268196678605397367698548996168432⟩,⟨-1863628382107646366792908507923345769,-1753859610505755988467033413013061320⟩,⟨-278294623231350905566614632476914266,-252995317731008361065554765459329854⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P169



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P170
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨251401665909867151058213407985695366457,251401665909867151058213407985695366458⟩,⟨568921969954029362844736942271628614291,591548119885917406439976148990341197276⟩,⟨555849083326716270989709845056372455236,556100484992626138140768058464358150606⟩,⟨303399112611343357951365490241964222689,303536335186020582446142227234384830669⟩⟩
def K : DyadicBox := ⟨2813106798882881038373014047014403958692,2817859262511521427972608857171245420695⟩
def mask : ℕ := 1267650600228229401496691671039
def R : DyadicBox := ⟨-76416021997624224886503951021896782,-71603808696238800854414935274120185⟩
def obs : Array DyadicBox := #[⟨-2982909343358741346966750636719092000,-2672958263024445605896199172580592494⟩,⟨-7302111559924406711182369924983631997,-6833474047892947726413436826822749594⟩,⟨-4438986516381968127268012792198843057,-4256975573928046526104899977670274513⟩,⟨-1580167338320761976939428723339093845,-1507418398338949471272566593822022280⟩,⟨-189011818876981914216049173833886775,-183720362514839126723740529735313138⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P170



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P171
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 2263 1000).hull (ratio 2353 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨274489264786128656112456439863400960338,274489264786128656112456439863400960339⟩,⟨621169206211009148782488923410876373244,645873240041760727832610002998582459678⟩,⟨606895764442130458664641188537979523307,607170253706916587320753644977842924271⟩,⟨394898918615513166200851340726406997561,395077525091594357139883837940665888115⟩⟩
def K : DyadicBox := ⟨3634916775765712617176380799136161232355,3641902029151896888990867942211205372576⟩
def mask : ℕ := 1267650600228133700004600610815
def R : DyadicBox := ⟨-94710087336247747974731213696568809,-87684901976159930786962600734651059⟩
def obs : Array DyadicBox := #[⟨-4012280470935620936403934752340164810,-3553042715058514024426812075376810727⟩,⟨-9357903675758330777566787921543240558,-8788552766322054679388336864588302662⟩,⟨-4909698802174216274604314828846047449,-4552538786587931643762489747291465049⟩,⟨-1881513918416805602835084947273863049,-1767249597336033078624083264591526359⟩,⟨-280273613759895772836222126065922109,-264011758033450951642827194799802358⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA2263B2353W48.P171
