import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P344
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨2,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨235654344996639940826025799368511054241,235654344996639940826025799368511054242⟩,⟨1296098897481519674543141896526810798325,1296098897481519674543141896526810798331⟩,⟨521031756787570909166343042403777940926,521267411132567549107169068203146451984⟩,⟨471308689993279881652051598737022108482,471308689993279881652051598737022108484⟩⟩
def K : DyadicBox := ⟨1196882729419190131393383289552597589602,1198152838110946209347184714484307936398⟩
def obs : Array DyadicBox := #[⟨34446320549247961876388683916701226,34680369186620955456425847672036693⟩,⟨112385705148464622061470251113720493,113015593892864813992707276688619850⟩,⟨266392047136037305420620504671955760,267550800843030256815318023273373268⟩,⟨359331890880914166655296331875066093,360398174717780239524701918152868831⟩,⟨249058913223652520336078546783415816,249469809184298001450372240737786169⟩,⟨87229412842562880970686972041600219,87285980210701119278708405766330103⟩,⟨17044440222880588756768766712054150,17046378435066608701055707544173826⟩,⟨2141864150098249953823971763729498,2142757547471669114782510783754569⟩,⟨185136404079510893423069454228994,185255444970421840099705487427877⟩,⟨10584643740445014752413294103096,10591010124631521709777689528228⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P344


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P345
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨2,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨240740968692673908022698651035964441797,240740968692673908022698651035964441798⟩,⟨1324075327809706494124842580697804429883,1324075327809706494124842580697804429889⟩,⟨532278281779502010638186717440517380813,532519022748194684546209416091553345258⟩,⟨481481937385347816045397302071928883594,481481937385347816045397302071928883596⟩⟩
def K : DyadicBox := ⟨1259699012068868874938903795310698390167,1261094143850377766045687963473640254859⟩
def obs : Array DyadicBox := #[⟨24144397969973670969170598599091204,24316585236840440200023118406824836⟩,⟨83414023946488415597397291247848128,83909935974182029908968908540314592⟩,⟨210325119995855895271314560818058619,211310961078729142128755813410175584⟩,⟨304283956189872285710702725905346218,305278869186016495063492820988092446⟩,⟨225573179565327954479293308124474201,225995783230204709912892795581022397⟩,⟨82765634550057268632027398471583108,82830349118487612365870869191578241⟩,⟨16461674123799737299478158899701692,16464034770637731936879753604714874⟩,⟨2069764260691073025456406103709174,2070543721264462987993546865140344⟩,⟨179819509752200133026202027462004,179935864088723085502834377597636⟩,⟨10457210285490481211290387959173,10463888123247867468866547790286⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P345


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P346
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨3,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨234720876192544301776830737536677543469,234720876192544301776830737536677543470⟩,⟨1290964819058993659772569056451726489079,1290964819058993659772569056451726489085⟩,⟨518967857261715451228572760693594048609,519202578137907995530349591431130726156⟩,⟨469441752385088603553661475073355086938,469441752385088603553661475073355086940⟩⟩
def K : DyadicBox := ⟨1185840586760647159799451715254439104692,1187089022833600989333846446071742980072⟩
def obs : Array DyadicBox := #[⟨36725724060716069606285326273193599,36973007607182942703991951760134143⟩,⟨118552095620436372995754376186459969,119209208303044856246797700117601602⟩,⟨277806924914793606213185011560383673,278998418926742990381250635776329590⟩,⟨369973856267577910993230161252262198,371051855992283342518748190116006786⟩,⟨253388852398770376529070408641616752,253797008906469154602004494725175756⟩,⟨88040191908876638125323587269545118,88095254264214611915926540481929507⟩,⟨17153236345025061605869277503559100,17155129117784259845357215075363719⟩,⟨2155200852318717245675835079004981,2156114129163355491235206094539904⟩,⟨186060726412673927625184498842209,186180090403052650489232278541921⟩,⟨10603565149707849563490323560554,10609871010605897790443791285439⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P346


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P347
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨17,by decide⟩,⟨3,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨241674437496769547071893712867797952569,241674437496769547071893712867797952570⟩,⟨1329209406232232508895415420772888739129,1329209406232232508895415420772888739135⟩,⟨534342181305357468575956999150701273129,534583855742854238123028892863569071086⟩,⟨483348874993539094143787425735595905138,483348874993539094143787425735595905140⟩⟩
def K : DyadicBox := ⟨1271730578225648040526360712318319396463,1273149984924905467001357707616796746496⟩
def obs : Array DyadicBox := #[⟨22594645657228815966081844312679975,22757189253329262638246602353247062⟩,⟨78871691855734250447024643222251392,79345571714877616323350383026048557⟩,⟨201114871256051164289331259655394396,202070193626487367226539026775037051⟩,⟨294739380197285367159263377307373497,295719950766446102788317071465538827⟩,⟨221292666401300203422596305766964582,221716794465258136882427129983309214⟩,⟨81937046325910343843195340343232424,82003240755968264505542687943758871⟩,⟨16356532701213173991187704880823127,16359008183370804861336643640866862⟩,⟨2056701950491748647721857380192955,2057459593683322579715635729515003⟩,⟨178798229863796666711348294883721,178913919481550130046224308632046⟩,⟨10429341828158370837413630473227,10436072701602237802303013395723⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P347
