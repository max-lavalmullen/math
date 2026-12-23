import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P236
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨149969435802442347793837491727093834103,149969435802442347793837491727093834104⟩,⟨824831896913432912866106204499016087566,824831896913432912866106204499016087572⟩,⟨331582422559200030972174694208604467201,331732391995002473319968531700331561039⟩,⟨299938871604884695587674983454187668206,299938871604884695587674983454187668208⟩⟩
def K : DyadicBox := ⟨595849260662721561274166330542601589805,596105262600520855625146400751839307613⟩
def obs : Array DyadicBox := #[⟨2553586523322274917770975939165963535,2558942836693606331497802604695183579⟩,⟨2965504131837779464554546310854507880,2969559038167551232557909920684900247⟩,⟨2664189051695743301640135605013760785,2666061670654174387319552044556833780⟩,⟨1564143972968126322936668154460226044,1564500357918134208139229194438525295⟩,⟨590333109504613296447723633658152805,590393269129625079786327634982211645⟩,⟨145283649731763149235462904592009622,145326740336186562107357750582404202⟩,⟨23526016979807666616791488272217602,23535107490339950861813654202864757⟩,⟨2510068007954637039180983105672888,2511035505729095201415353681592426⟩,⟨177016756413168637688650181956031,177074522728817365296342358673607⟩,⟨8330961524329967219370910337527,8333017380919558019098740608518⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P236


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P237
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨163090341764821038592467147110132920435,163090341764821038592467147110132920436⟩,⟨896996879706515712258569309105731062392,896996879706515712258569309105731062398⟩,⟨360592745642019316327944862260503887081,360755835983784137366537329407614020005⟩,⟨326180683529642077184934294220265840870,326180683529642077184934294220265840872⟩⟩
def K : DyadicBox := ⟨649820273083535437044182808664237546765,650150466273067889310850508697959336025⟩
def obs : Array DyadicBox := #[⟨1628072398501870028608173810694496535,1632388919787572241836582609269556163⟩,⟨2173148396100315052491449212211995464,2177001435349607624718416500304488584⟩,⟨2198966750565358795171121807966489395,2201150488217513557179978249950560810⟩,⟨1397672390201024376082201167416924800,1398248465450884072242466741920358808⟩,⟨555213650152931886796107503769860168,555258578674632660196030988954994716⟩,⟨141889341180423948246647577735868649,141926636596677301925190941340035688⟩,⟨23776753272205545291325966465539072,23786263082037863302160332245319737⟩,⟨2616287811474101281008151505841719,2617388606889184138846853102015440⟩,⟨188805769406898197295570893993103,188873706515734672470268254413093⟩,⟨9007875214279756035007015136764,9010285012265298804182485548765⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P237


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P238
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨149771005775880091211234945065957969297,149771005775880091211234945065957969298⟩,⟨823740531767340501661792197862768831133,823740531767340501661792197862768831139⟩,⟨331143693770470881668040463540833070115,331293464776246761759251698485899028088⟩,⟨299542011551760182422469890131915938594,299542011551760182422469890131915938596⟩⟩
def K : DyadicBox := ⟨595101633391311234092503574042056107775,595356637818743701056527126138327944042⟩
def obs : Array DyadicBox := #[⟨2569616207529661967233280431006621170,2574986140227427499792867569992085009⟩,⟨2978276181892894866001537265361975304,2982332311298317639669257055572945432⟩,⟨2671112410740534499031938945536861669,2672979858316136490120591984580497672⟩,⟨1566440794396122962129193629978752467,1566794042324492825729614588749113724⟩,⟨590756966047288383091285926704678210,590817818992913925718457564509742441⟩,⟨145304303445250120918679424332762507,145347448923643122830112343574237175⟩,⟨23517319419056576614179979365220058,23526400331239236666588757110832912⟩,⟨2508051852959838650064852267086015,2509017322973183518282290277680738⟩,⟨176820303124313252319748069186710,176877928473041330385324828067217⟩,⟨8320265698856001278920474491270,8322316838264653855863423173490⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P238


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P239
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨11,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨163288771791383295175069693771268785241,163288771791383295175069693771268785242⟩,⟨898088244852608123462883315741978318825,898088244852608123462883315741978318831⟩,⟨361031474430748465632079092928275284167,361194763202539848927254162622046552956⟩,⟨326577543582766590350139387542537570482,326577543582766590350139387542537570484⟩⟩
def K : DyadicBox := ⟨650709245937543355813450765677092301408,651040696118569955449386407511300876281⟩
def obs : Array DyadicBox := #[⟨1616123700084586431453390534356156068,1620423010146391206253986075015519798⟩,⟨2162038457194800394588514961231781660,2165886597960370873913378408004966825⟩,⟨2191886201004501932095300792128542556,2194073981241840387369507417350656609⟩,⟨1394967571453128650557871397538926552,1395547086989916610755194111312603117⟩,⟨554587671846336048250093870725372725,554632850865779327062852641641597102⟩,⟨141809185091529095866480158025507304,141846358936705819669753544969875245⟩,⟨23775604033231013665860898264673527,23785116354716610524170989641351408⟩,⟨2617459047686802707743339974296686,2618561805944144046918538702178657⟩,⟨188964196193518222578702950657411,189032300051061923709678161946418⟩,⟨9017607680325410617620039107031,9020023527500071314605715916446⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P239
