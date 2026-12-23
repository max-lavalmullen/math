import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P396
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨258859793217142656102117366105259661769,258859793217142656102117366105259661770⟩,⟨1423728862694284608561645513578928139729,1423728862694284608561645513578928139735⟩,⟨572339002803102412641781496458729112171,572597862596319555297883613824834371836⟩,⟨517719586434285312204234732210519323538,517719586434285312204234732210519323540⟩⟩
def K : DyadicBox := ⟨1524940912305301029328137401968738177097,1526893759226254590062589523168071283579⟩
def obs : Array DyadicBox := #[⟨6268216206588417622609005793527324,6320676502543525408344941572123544⟩,⟨26249679193282975181874100819831469,26438577190563171900655986892950471⟩,⟨81597350852078884599418899978513276,82083096886106016164033536695656513⟩,⟨151524541954047675086782884555216644,152201607478924313719573123683243567⟩,⟨146165526971067667178357996259862196,146579197312590716666837903941500207⟩,⟨66027052403832870979471627115096583,66118295494113559604119529410071079⟩,⟨14490949962716798323478821639092826,14496901482841375659832113487837136⟩,⟨1834528267521287147599608867094781,1834854972912307366463019032297973⟩,⟨158690559026726357199292295774202,158785055753022288575855456480865⟩,⟨9678094099721962179491290653176,9685424240042710201232956051192⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P396


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P397
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨271980699179521346900747021488298748101,271980699179521346900747021488298748102⟩,⟨1495893845487367407954108618185643114555,1495893845487367407954108618185643114561⟩,⟨601349325885921697997551664510628532051,601621306585101219344452411532116830802⟩,⟨543961398359042693801494042976597496202,543961398359042693801494042976597496204⟩⟩
def K : DyadicBox := ⟨1766468666403849979359653811792971416355,1768966117472575162816450739485295998040⟩
def obs : Array DyadicBox := #[⟨2184088044318132720573431187563787,2204407568490671635982817193500013⟩,⟨10408983695492809900402025065888594,10493650542718299400347400323716706⟩,⟨37196198003996375596787982403208982,37453358725680533062198440408996271⟩,⟨82164185058017887381177282830737177,82610552209837374536128121586114285⟩,⟨97219150717072695876975707933192037,97576917532906430801522378857973497⟩,⟨53081087032504854442490734812008993,53185466706563507635168553209596964⟩,⟨13064334329028273996628322553116817,13073821483337305480704206312660447⟩,⟨1695010034546931198088914352495038,1695209659712560472979628034575356⟩,⟨143800829811857286449851441926950,143870698927477747029244709988146⟩,⟨8858983375602012692749013655051,8866066976725831806990587799691⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P397


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P398
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨258661363190580399519514819444123796963,258661363190580399519514819444123796964⟩,⟨1422637497548192197357331506942680883296,1422637497548192197357331506942680883302⟩,⟨571900274014373263337647265790957715085,572158935377563843737166780610401838885⟩,⟨517322726381160799039029638888247593926,517322726381160799039029638888247593928⟩⟩
def K : DyadicBox := ⟨1521638840717429984729682305068069678744,1523584470783189397585952400729056918189⟩
def obs : Array DyadicBox := #[⟨6365824237635270930473271435402874,6419013105347915950729973204306805⟩,⟨26604762342577609509306496373389282,26795843476587593408594959933152312⟩,⟨82520316665559561385666553210126449,83010377477569651950440068376613564⟩,⟨152826496359501684553398871657851840,153507233377014656018364484453895644⟩,⟨146974749246668527172785279593125620,147388967298984301318657678959129587⟩,⟨66218252325881947190955779940053511,66309244147919798323271921245651468⟩,⟨14512128774761487024176145625350890,14518028879009379938041006496078985⟩,⟨1836846481915158493778679151277305,1837178331681562402834337441780117⟩,⟨158926200406091247768127116112128,159021027220884448848356064524797⟩,⟨9689138045936888130890096437634,9696466564297244799781315307952⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P398


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P399
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨19,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨272179129206083603483349568149434612907,272179129206083603483349568149434612908⟩,⟨1496985210633459819158422624821890370988,1496985210633459819158422624821890370994⟩,⟨601788054674650847301685895178399929137,602060233803856930905169244746549363753⟩,⟨544358258412167206966699136298869225814,544358258412167206966699136298869225816⟩⟩
def K : DyadicBox := ⟨1770499579589724859471585723618130092918,1773006385987605640144482171240434975012⟩
def obs : Array DyadicBox := #[⟨2148494675885602695351803526624273,2168513968114422576157691978408742⟩,⟨10258823735879283270066649560777313,10342416682846695153074116910476932⟩,⟨36734043083213569246439838458027862,36988549851063105164864269104016713⟩,⟨81350146338174969784035237098198178,81793316117729554868426923381992468⟩,⟨96556495100590911957664228721428523,96913157343420561779897265730391443⟩,⟨52882197824683075326555289504903556,52986712655405944618944241433838588⟩,⟨13042035964276222365493635802588136,13051577666761610119146665594572751⟩,⟨1693095414972281067899760144005905,1693296388493498097301830157781636⟩,⟨143590922148739952567703423681754,143660389502796811041758524746838⟩,⟨8845577241481585672340299317204,8852651551438655910011191999253⟩]
def chunk (j : Fin 10) : DyadicBox := obs[j.val]?.getD (integer 0)
theorem checked_T : shiftAffineDataW41 A B (highTimeBoxW44 p) = T := by decide +kernel
theorem checked_K : longHighCoeffW44 B W p = some K := by decide +kernel

theorem checked00 :
    longHighChunkW44 T K ObsCacheN10W40.table 0 = some (chunk 0) := by decide +kernel

theorem checked01 :
    longHighChunkW44 T K ObsCacheN10W40.table 1 = some (chunk 1) := by decide +kernel

theorem checked02 :
    longHighChunkW44 T K ObsCacheN10W40.table 2 = some (chunk 2) := by decide +kernel

theorem checked03 :
    longHighChunkW44 T K ObsCacheN10W40.table 3 = some (chunk 3) := by decide +kernel

theorem checked04 :
    longHighChunkW44 T K ObsCacheN10W40.table 4 = some (chunk 4) := by decide +kernel

theorem checked05 :
    longHighChunkW44 T K ObsCacheN10W40.table 5 = some (chunk 5) := by decide +kernel

theorem checked06 :
    longHighChunkW44 T K ObsCacheN10W40.table 6 = some (chunk 6) := by decide +kernel

theorem checked07 :
    longHighChunkW44 T K ObsCacheN10W40.table 7 = some (chunk 7) := by decide +kernel

theorem checked08 :
    longHighChunkW44 T K ObsCacheN10W40.table 8 = some (chunk 8) := by decide +kernel

theorem checked09 :
    longHighChunkW44 T K ObsCacheN10W40.table 9 = some (chunk 9) := by decide +kernel

theorem allChunks (j : Fin 10) :
    longHighChunkW44 T K ObsCacheN10W40.table j = some (chunk j) := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09

theorem cert :
    ∃ K, longHighCoeffW44 B W p = some K ∧
      longHighRowW44 (shiftAffineDataW41 A B (highTimeBoxW44 p)) K ObsCacheN10W40.table p = some (row p) := by
  refine ⟨K,checked_K,?_⟩
  rw [checked_T,longHighRow_from_chunks_w44 _ _ _ _ _ allChunks]
  decide +kernel

#print axioms cert
end MathProofs.SequentialRobustLearning.LongHighStateW44.P399
