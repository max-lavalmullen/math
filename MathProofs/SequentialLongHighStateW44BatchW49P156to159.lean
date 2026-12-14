import MathProofs.SequentialLongHighStateW44Literals


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P156
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨8,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨95524257095092193639697554538010920270,95524257095092193639697554538010920271⟩,⟨525383414023007065018336549959060061485,525383414023007065018336549959060061491⟩,⟨211204132437248840137371293083542144716,211299656694343932331010990638080155640⟩,⟨191048514190184387279395109076021840540,191048514190184387279395109076021840542⟩⟩
def K : DyadicBox := ⟨449369419642588552459944264019817216915,449447740376772658157791526966548607296⟩
def obs : Array DyadicBox := #[⟨8089765558784687830143843035712924512,8094669709918641073823821586240418509⟩,⟨6510971259395922850443941438014664523,6513695946481551408127330471552136643⟩,⟨4002461907414412752398261808593832645,4003230457400518329419930917151192348⟩,⟨1774866915301992143252212542540050940,1775229508077922370704531639799971912⟩,⟨548092499363017347032666914722490440,548239432315635294329522444590459758⟩,⟨115968230526301159226672319674415814,116003728860748700459773255938712041⟩,⟨16718075653862969528540876799602374,16723361208326653845790971261419305⟩,⟨1641679490185310303908094761250388,1642176054220717855976332131275609⟩,⟨110084477862382440559687987927389,110114476305904102136347464789244⟩,⟨5059942288575147444036255598971,5061126964249227423955830755081⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P156


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P157
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨8,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨108645163057470884438327209921050006602,108645163057470884438327209921050006603⟩,⟨597548396816089864410799654565775036311,597548396816089864410799654565775036317⟩,⟨240214455520068125493141461135441564596,240323100683125596377579788345362614606⟩,⟨217290326114941768876654419842100013204,217290326114941768876654419842100013206⟩⟩
def K : DyadicBox := ⟨475512930204860382534340647755002967336,475620141398448325676360274716220726406⟩
def obs : Array DyadicBox := #[⟨6770748992349815188602816434674735501,6776538239913320427078875187624931648⟩,⟨5783300606162913145353007093661953627,5786596766663618183084314860339420955⟩,⟨3835601763940037175042851051151373129,3836490457014527211703635959261518476⟩,⟨1814175701356692720205039449954725468,1814443338837390162848615175099462066⟩,⟨587884623144960688969276552674729584,588030356986472764753827097414176016⟩,⟨128759070290875172088181463192990555,128798831780566601340807240248424438⟩,⟨19005182149023629679079957018114664,19011408756259394992076522027083773⟩,⟨1893756870938451843995707758819126,1894348005965341944166247183332929⟩,⟨127945083139528941221967220767275,127980247079934029814011057918024⟩,⟨5894857238306728692463306437232,5896201366071266024786755961373⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P157


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P158
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨9,by decide⟩,false)
def T : ShiftAffineCachedW41 := ⟨⟨95325827068529937057095007876875055464,95325827068529937057095007876875055465⟩,⟨524292048876914653814022543322812805052,524292048876914653814022543322812805058⟩,⟨210765403648519690833237062415770747630,210860729475588220770294157423647622689⟩,⟨190651654137059874114190015753750110928,190651654137059874114190015753750110930⟩⟩
def K : DyadicBox := ⟨449010333800026440042902029234051943794,449088267131344377167192598020795541896⟩
def obs : Array DyadicBox := #[⟨8107633623185465681264739187975705200,8112521826319146087665152006981424155⟩,⟨6520235117011785001923094024510781571,6522950423916757850132825530302902432⟩,⟨4003893395011991566423592518992914041,4004661192546025825543763363718710553⟩,⟨1773812620533502020726460299445101096,1774176242029016623233602683286145378⟩,⟨547368603453652392923388943266376518,547515486585429609953401920595869871⟩,⟨115755035951051584395614465196356656,115790466724986871891554555415907893⟩,⟨16681559112155546917724504602212063,16686831027884257954181686975910692⟩,⟨1637751641089190260833124681905707,1638246863407096865730412950538912⟩,⟨109809808466802904055268338172835,109839733375608377498491829690078⟩,⟨5047179895504199518998405583815,5048362259735434223218120783890⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P158


open Set
namespace MathProofs.SequentialRobustLearning.LongHighStateW44.P159
open DyadicBox
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def p : HighTimeW44 := (⟨7,by decide⟩,⟨9,by decide⟩,true)
def T : ShiftAffineCachedW41 := ⟨⟨108843593084033141020929756582185871408,108843593084033141020929756582185871409⟩,⟨598639761962182275615113661202022292744,598639761962182275615113661202022292750⟩,⟨240653184308797274797275691803212961683,240762027901881307938296621559795147557⟩,⟨217687186168066282041859513164371742816,217687186168066282041859513164371742818⟩⟩
def K : DyadicBox := ⟨475946314294939473362721180762984353837,476054015582477014649456779995473386147⟩
def obs : Array DyadicBox := #[⟨6749301429684845064907974512327622718,6755100998349091433341847223319491307⟩,⟨5770870500725238884458419826550592841,5774174411004121556447212152125865103⟩,⟨3832062879790421813897758338225409874,3832954762216544678405415459834397721⟩,⟨1814303292699763508251354096109646278,1814569099555397224903614318020290517⟩,⟨588354692394388406161043375388152426,588500334639983987907569498301898005⟩,⟨128930228824656749307980835837830611,128970050282087519637262909824129986⟩,⟨19037519734905094196883741719613400,19043761081973089118727907666922701⟩,⟨1897430545782905156119971874401158,1898023203074828029110116621908986⟩,⟨128209670861734937646624049956373,128244918115082890348883951948973⟩,⟨5907323525240520843659142077669,5908670195094834355013338020949⟩]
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
end MathProofs.SequentialRobustLearning.LongHighStateW44.P159
