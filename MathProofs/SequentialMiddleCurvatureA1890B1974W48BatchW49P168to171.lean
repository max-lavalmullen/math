import MathProofs.SequentialMiddleCurvatureReplayW48
import MathProofs.SequentialMiddleObsCacheN5W40Certified



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P168
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨253107381167707293076055738110796891068,253107381167707293076055738110796891069⟩,⟨478372950406966783913745345029406124117,499633970425054196532134027030713062971⟩,⟨559620419761800824991159236962971926151,559873527142968532284235292701082723045⟩,⟨309616633059604364030646407202987810163,309756667719513728283939327332885136182⟩⟩
def K : DyadicBox := ⟨2864674864704979845402109478385251345016,2869561609802647304143275156425984184457⟩
def mask : ℕ := 1267650600228229401490982174719
def R : DyadicBox := ⟨-95592865010416913079478909707561022,-88778425273838989477763929782068148⟩
def obs : Array DyadicBox := #[⟨-3045136474616899688083356419770704338,-2755988776494275002777776485034119935⟩,⟨-7515163404234362618735051556650879674,-6865159583686210736979224003387162819⟩,⟨-5284314074841072529527718732648535178,-5032902324688938634004650676627959957⟩,⟨-1778289670607884887049372421870607796,-1708180195377796110048077753571060313⟩,⟨-170161717452454613209715597818531697,-162436747019607157548126834652968975⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P168



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P169
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨4,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨272783549528288514094614109738299435727,272783549528288514094614109738299435728⟩,⟨515560908608465291638820667405385933523,538474726768841526822768252623403086128⟩,⟨603124428007045904663191796631380052392,603397211556574193177286410741118351831⟩,⟨387582697763339208728519998413947186893,387757995229537010270233485523134860890⟩⟩
def K : DyadicBox := ⟨3563991408158668391783662250138065187284,3570776700909944304572984084010475213810⟩
def mask : ℕ := 1267650600228229401153063182335
def R : DyadicBox := ⟨-114431604149824014731166230070559711,-105731182715953879082054574376343648⟩
def obs : Array DyadicBox := #[⟨-4256140370095777873237948557582422484,-3631703365195530144557678441315226054⟩,⟨-8792133533063907450573886672774790548,-8266750342251323483468250865749472532⟩,⟨-5765130573398647838992233741412253191,-5439475759541097837989497876983000825⟩,⟨-2244716838406612029039068525575951235,-2111291373594959441933936590251013766⟩,⟨-241470548690560712605390144678507468,-230928326624829525320872349579085176⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P169



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P170
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,false)
def T : FixedAffineW43 := ⟨⟨251401665909867151058213407985695366457,251401665909867151058213407985695366458⟩,⟨475149148569648915500023341092964242603,496266888506077756188913267363762653389⟩,⟨555849083326716270989709845056372455236,556100484992626138140768058464358150606⟩,⟨303399112611343357951365490241964222689,303536335186020582446142227234384830669⟩⟩
def K : DyadicBox := ⟨2813106798882881038373014047014403958692,2817859262511521427972608857171245420695⟩
def mask : ℕ := 1267650600228229401495293919231
def R : DyadicBox := ⟨-80685422359245992840657092913698267,-75701772071840413015108131950002165⟩
def obs : Array DyadicBox := #[⟨-2964115334766429640720580673528371247,-2682131798324728785565485330368989466⟩,⟨-7318461059260424219532598431921915860,-6842747385997977926053801766681482109⟩,⟨-5228832240107408125986934078099755897,-4984630123278441801484831166619589631⟩,⟨-1738325217182443303225131752438726229,-1672065001653640776103279826769887118⟩,⟨-164935091348222039521679248161505364,-157452747385608692534867508062454906⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P170



open Set
namespace MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P171
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
def A : DyadicBox := (ratio 1890 1000).hull (ratio 1974 1000)
def B : DyadicBox := (ratio 2211 1000).hull (ratio 2212 1000)
def W : DyadicBox := (ratio 47865 100000).hull (ratio 47877 100000)
def p : MiddleCurvTimeW48 := (⟨8,by decide⟩,⟨5,by decide⟩,true)
def T : FixedAffineW43 := ⟨⟨274489264786128656112456439863400960338,274489264786128656112456439863400960339⟩,⟨518784710445783160052542671341827815038,541841808687817967165989012290353495710⟩,⟨606895764442130458664641188537979523307,607170253706916587320753644977842924271⟩,⟨394898918615513166200851340726406997561,395077525091594357139883837940665888115⟩⟩
def K : DyadicBox := ⟨3634916775765712617176380799136161232355,3641902029151896888990867942211205372576⟩
def mask : ℕ := 1267650600228229401152937353215
def R : DyadicBox := ⟨-100115194173309608445233775626607875,-92517984897530189487367696171459431⟩
def obs : Array DyadicBox := #[⟨-4368474540187141609017614952333073411,-3726342020546039087855150265059462000⟩,⟨-8914882200859957214330317311717913645,-8399140900281186378590953023871710136⟩,⟨-5792095563996404353464250164922881509,-5461357926433209765431510011515560221⟩,⟨-2284166229914509358926510520466463101,-2143806448944870128506375464073568284⟩,⟨-248658545083987851869818903323247237,-237892634828876091273085417328272442⟩]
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
end MathProofs.SequentialRobustLearning.MiddleCurvA1890B1974W48.P171
